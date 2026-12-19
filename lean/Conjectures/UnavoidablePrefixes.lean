import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Preserving conditional point bounds for unavoidable hypergraphs

For each partition, charge the current family for every original fiber
it still meets. Maximizing the resulting score proves the simultaneous
prefix thinning in the dense embedding argument, with no deletion order.
-/

namespace UnavoidablePrefixes
open Finset
open scoped Classical
noncomputable section

variable {Ω I P : Type*} {S A B : Finset Ω} {x : Ω}

def fiber (S : Finset Ω) (p : Ω → P) (x : Ω) :=
  S.filter fun y => p y = p x

private def covered (S : Finset Ω) (p : Ω → P) (B : Finset Ω) :=
  S.filter fun y => p y ∈ B.image p

private theorem remove_fiber (p : Ω → P) (hx : x ∈ B) :
    (covered S p (B \ fiber B p x)).card + (fiber S p x).card ≤ (covered S p B).card := by
  have h : fiber S p x ⊆ covered S p B := by
    intro y hy
    obtain ⟨hs,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hs,mem_image.mpr ⟨x,hx,he.symm⟩⟩
  have h' : covered S p (B \ fiber B p x) ⊆ covered S p B \ fiber S p x := by
    intro y hy
    obtain ⟨hs,ht⟩ := mem_filter.mp hy
    obtain ⟨z,hz,hzy⟩ := mem_image.mp ht
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,mem_image.mpr ⟨z,hb,hzy⟩⟩,?_⟩
    exact fun he => hn (mem_filter.mpr ⟨hb,hzy.trans (mem_filter.mp he).2⟩)
  have h₁ := card_le_card h'
  rw [card_sdiff_of_subset h] at h₁
  have h₂ := card_le_card h
  omega

private def charge (S : Finset Ω) (p : I → Ω → P) (T : Finset I) (B : Finset Ω) :=
  ∑ i ∈ T, (covered S (p i) B).card

private theorem remove_charge (S : Finset Ω) (p : I → Ω → P) {T : Finset I}
    {i : I} (hi : i ∈ T) (hx : x ∈ B) :
    charge S p T (B \ fiber B (p i) x) + (fiber S (p i) x).card ≤ charge S p T B := by
  unfold charge
  rw [← sum_erase_add T _ hi, ← sum_erase_add T (fun j => (covered S (p j) B).card) hi,
    add_assoc]
  refine Nat.add_le_add (sum_le_sum ?_) (remove_fiber _ hx)
  intro j _
  apply card_le_card
  intro y hy
  obtain ⟨hs,ht⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hs,image_mono _ sdiff_subset ht⟩

/-- From a family A of good outcomes, retain at least a 1/K share
of every surviving original fiber for every partition in T. The total
loss is at most the number of partitions times the size of S divided by K. -/
theorem thinning (S A : Finset Ω) (p : I → Ω → P) (T : Finset I) (K : ℕ) :
    ∃ B ⊆ A, K*A.card ≤ K*B.card + T.card*S.card ∧
      ∀ x ∈ B, ∀ i ∈ T, (fiber S (p i) x).card ≤ K*(fiber B (p i) x).card := by
  let score (B : Finset Ω) : ℤ := ((K*B.card : ℕ) : ℤ) - charge S p T B
  obtain ⟨B,hB,hmax⟩ := exists_max_image A.powerset score ⟨A,mem_powerset.mpr (Subset.refl _)⟩
  have hb := mem_powerset.mp hB
  refine ⟨B,hb,?_,?_⟩
  · have h := hmax A (mem_powerset.mpr (Subset.refl _))
    have h' : charge S p T A ≤ T.card*S.card := by
      calc
        _ ≤ ∑ _i ∈ T, S.card := sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
        _ = _ := by simp
    unfold score at h
    omega
  · intro x hx i hi
    let F := fiber B (p i) x
    have h := hmax (B \ F) (mem_powerset.mpr (sdiff_subset.trans hb))
    have h' := remove_charge S p hi hx
    have sub : F ⊆ B := filter_subset _ _
    have he : K*(B \ F).card + K*F.card = K*B.card := by
      rw [← Nat.mul_add,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
    unfold score at h
    unfold F at h he
    omega

/-- Under the uniform distribution on S, the probability of E given the
value of p on the outcome x. Only nonempty fibers are used below. -/
def conditional (S : Finset Ω) (p : Ω → P) (x : Ω) (E : Ω → Prop) : ℝ :=
  (((fiber S p x).filter E).card : ℝ) / (fiber S p x).card

theorem transfer (sub : B ⊆ S) (hx : x ∈ B) (p : Ω → P) {K : ℕ}
    (h : (fiber S p x).card ≤ K*(fiber B p x).card) (E : Ω → Prop) :
    conditional B p x E ≤ K * conditional S p x E := by
  have pos (T : Finset Ω) (ht : x ∈ T) : (0:ℝ) < (fiber T p x).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨ht,rfl⟩⟩)
  have he : ((fiber B p x).filter E).card ≤ ((fiber S p x).filter E).card :=
    card_le_card (filter_subset_filter _ (filter_subset_filter _ sub))
  unfold conditional
  rw [← mul_div_assoc, div_le_div_iff₀ (pos B hx) (pos S (sub hx))]
  exact_mod_cast (Nat.mul_le_mul he h).trans_eq (by ring)

/-- Read the first i coordinates in order π. Every outcome is an ordered
edge of a partite host. The empty prefix corresponds to i = 0. -/
def initial {r : ℕ} (π : Equiv.Perm (Fin r)) (i : Fin r) (x : Fin r → Ω) :=
  fun j : Fin r => if j < i then some (x (π j)) else none

/-- The common-order and prefix-cleaning step in the dense embedding.
If at least half the edges have been assigned a good order, at least
1/(4r!) of all edges survive with a single order. Every conditional
event probability, in particular the probability of any prescribed
later coordinate, grows by a factor of at most 4r·r!. -/
theorem common_order {r : ℕ} (hr : 0 < r) {S A : Finset (Fin r → Ω)}
    (hs : S.Nonempty) (sub : A ⊆ S) (hg : S.card ≤ 2*A.card)
    (order : (Fin r → Ω) → Equiv.Perm (Fin r)) :
    ∃ π : Equiv.Perm (Fin r), ∃ B ⊆ A,
      B.Nonempty ∧ S.card ≤ 4*r.factorial*B.card ∧
      ∀ x ∈ B, order x = π ∧ ∀ i E, conditional B (initial π i) x E ≤
        ((4*r*r.factorial : ℕ) : ℝ) * conditional S (initial π i) x E := by
  let chosen (π : Equiv.Perm (Fin r)) := A.filter fun x => order x = π
  obtain ⟨π,_,hmax⟩ := exists_max_image univ (fun π => (chosen π).card) univ_nonempty
  have hc : A.card ≤ r.factorial * (chosen π).card := by
    calc
      _ = ∑ σ, (chosen σ).card := card_eq_sum_card_fiberwise
        (f:=order) (fun _ _ => mem_univ _)
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), (chosen π).card := sum_le_sum hmax
      _ = _ := by simp [Fintype.card_perm]
  have hsub : chosen π ⊆ A := filter_subset _ _
  obtain ⟨B,hB,hsize,hf⟩ := thinning S (chosen π) (initial π) univ (4*r*r.factorial)
  rw [card_univ, Fintype.card_fin] at hsize
  have hb : S.card ≤ 4*r.factorial*B.card := by
    apply (Nat.le_of_mul_le_mul_left _ hr)
    nlinarith [Nat.mul_le_mul_left (2*r) (hg.trans (Nat.mul_le_mul_left 2 hc))]
  have hp : B.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,mul_zero] at hb
    exact (card_pos.mpr hs).not_ge hb
  refine ⟨π,B,hB.trans hsub,hp,hb,?_⟩
  intro x hx
  exact ⟨(mem_filter.mp (hB hx)).2,fun i E =>
    transfer (hB.trans (hsub.trans sub)) hx _ (hf x hx i (mem_univ i)) E⟩

end
end UnavoidablePrefixes
