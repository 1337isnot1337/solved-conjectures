import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Hom.Defs

/-! Avoiding simultaneous binary linear equalities. Each forbidden event is a
whole fibre of an additive map. All tests are relative to the current space. -/

namespace ForcedModFour

open Finset

variable {X Y I : Type} [AddCommGroup X] [AddCommGroup Y] [DecidableEq Y]

/-- An affine slice, allowing the empty set to represent inconsistency. -/
def Slice (s : Finset X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x - y + z ∈ s

private theorem small_step {s : Finset X} (hs : Slice s) (f : X →+ Y) (b : Y)
    (h : (s.image f).card ≤ 2 ∨ b ∉ s.image f) :
    Slice (s.filter fun x => f x ≠ b) := by
  intro x hx y hy z hz
  obtain ⟨hx, hx'⟩ := mem_filter.mp hx
  obtain ⟨hy, hy'⟩ := mem_filter.mp hy
  obtain ⟨hz, hz'⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hs x hx y hy z hz, ?_⟩
  by_cases hb : b ∈ s.image f
  · have e : f x = f y := by
      by_contra hxy
      have := two_lt_card.mpr ⟨f x, mem_image_of_mem f hx, f y, mem_image_of_mem f hy,
        b, hb, hxy, hx', hy'⟩
      exact (not_lt_of_ge (h.resolve_right (not_not.mpr hb))) this
    simpa only [map_add, map_sub, e, sub_self, zero_add] using hz'
  · exact fun he => hb (mem_image.mpr ⟨_, hs x hx y hy z hz, he⟩)

/-- A binary affine image with three distinct points contains a fourth. -/
private theorem four_image (two : ∀ y : Y, y + y = 0)
    {s : Finset X} (hs : Slice s) (f : X →+ Y) (h : 2 < (s.image f).card) :
    4 ≤ (s.image f).card := by
  by_contra! hn
  obtain ⟨a,b,c,hab,hac,hbc,H⟩ := card_eq_three.mp (show (s.image f).card = 3 by omega)
  have key (u : Y) (hu : u ∈ ({a,b,c} : Finset Y)) : ∃ x ∈ s, f x = u :=
    mem_image.mp (H.symm ▸ hu : u ∈ s.image f)
  obtain ⟨x,hx,rfl⟩ := key a (by simp)
  obtain ⟨y,hy,rfl⟩ := key b (by simp)
  obtain ⟨z,hz,rfl⟩ := key c (by simp)
  have h4 := mem_image_of_mem f (hs x hx y hy z hz)
  have neg : -f y = f y := neg_eq_of_add_eq_zero_left (two (f y))
  rw [H, map_add, map_sub, sub_eq_add_neg, neg] at h4
  simp only [mem_insert, mem_singleton] at h4
  rcases h4 with ha | hb | hc
  · rw [add_assoc] at ha
    exact hbc (add_left_cancel (a := f y)
      ((add_left_cancel (ha.trans (add_zero (f x)).symm)).trans (two (f y)).symm) |>.symm)
  · rw [add_comm (f x) (f y), add_assoc] at hb
    exact hac (add_left_cancel (a := f x)
      ((add_left_cancel (hb.trans (add_zero (f y)).symm)).trans (two (f x)).symm) |>.symm)
  · have eq := add_right_cancel (hc.trans (zero_add (f z)).symm)
    exact hab (add_left_cancel ((two (f x)).trans eq.symm))

private theorem quarter (two : ∀ y : Y, y + y = 0)
    {s : Finset X} (hs : Slice s) (f : X →+ Y) (b : Y)
    (hb : b ∈ s.image f) (h : 2 < (s.image f).card) :
    4 * (s.filter fun x => f x = b).card ≤ s.card := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have le (t : Y) (ht : t ∈ s.image f) :
      (s.filter fun u => f u = f x).card ≤ (s.filter fun u => f u = t).card := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    apply card_le_card_of_injOn (fun u => u - x + y)
    · intro u hu
      obtain ⟨h1,h2⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hs u h1 x hx y hy, by simp [h2]⟩
    · exact fun _ _ _ _ he => sub_left_inj.mp (add_right_cancel he)
  calc
    _ ≤ (s.image f).card * (s.filter fun u => f u = f x).card :=
        Nat.mul_le_mul_right _ (four_image two hs f h)
    _ = ∑ _ ∈ s.image f, (s.filter fun u => f u = f x).card := by simp
    _ ≤ ∑ t ∈ s.image f, (s.filter fun u => f u = t).card := sum_le_sum le
    _ = s.card := (card_eq_sum_card_image f s).symm

variable [DecidableEq I] (f : I → X →+ Y) (b : I → Y)

/-- Indices that still exclude a nonempty fibre with at least three image values. -/
def live (s : Finset X) (J : Finset I) : Finset I :=
  J.filter fun i => 2 < (s.image (f i)).card ∧ b i ∈ s.image (f i)

/-- Eliminate redundant or forced conditions, recomputing the images after each
step. Any eligible index works. The specification does not depend on the order. -/
noncomputable def reduce (s : Finset X) (J : Finset I) : Finset X × Finset I :=
  if h : ∃ i ∈ J, i ∉ live f b s J then
    reduce (s.filter fun x => f h.choose x ≠ b h.choose) (J.erase h.choose)
  else (s,J)
termination_by J.card
decreasing_by exact card_erase_lt_of_mem h.choose_spec.1

def Good (s : Finset X) (J : Finset I) : Prop :=
  ∃ x ∈ s, ∀ i ∈ J, f i x ≠ b i

theorem reduction (s : Finset X) (J : Finset I) (hs : Slice s) :
    let r := reduce f b s J
    Slice r.1 ∧ r.2 ⊆ live f b s J ∧ r.2 = live f b r.1 r.2 ∧
    (Good f b s J ↔ Good f b r.1 r.2) := by
  induction J using Finset.strongInductionOn generalizing s with
  | _ J ih =>
    rw [reduce]
    split
    next h =>
      let i := h.choose
      have hi : i ∈ J := h.choose_spec.1
      have hrem : (s.image (f i)).card ≤ 2 ∨ b i ∉ s.image (f i) := by
        by_cases hh : 2 < (s.image (f i)).card
        · exact .inr fun hb => h.choose_spec.2 (mem_filter.mpr ⟨hi,hh,hb⟩)
        · exact .inl (le_of_not_gt hh)
      let t := s.filter fun x => f i x ≠ b i
      obtain ⟨h1,h2,h3,h4⟩ := ih (J.erase i) (erase_ssubset hi) t (small_step hs _ _ hrem)
      refine ⟨h1, h2.trans ?_, h3, Iff.trans ?_ h4⟩
      · intro j hj
        obtain ⟨hj,hc,hb⟩ := mem_filter.mp hj
        have sub : t.image (f j) ⊆ s.image (f j) := image_mono (f j) (filter_subset _ _)
        exact mem_filter.mpr ⟨mem_of_mem_erase hj, hc.trans_le (card_le_card sub), sub hb⟩
      · constructor
        · rintro ⟨x,hx,hg⟩
          exact ⟨x,mem_filter.mpr ⟨hx,hg i hi⟩,fun j hj => hg j (mem_of_mem_erase hj)⟩
        · rintro ⟨x,hx,hg⟩
          obtain ⟨hx,hx'⟩ := mem_filter.mp hx
          refine ⟨x,hx,fun j hj => ?_⟩
          by_cases eq : j = i
          · exact eq.symm ▸ hx'
          · exact hg j (mem_erase.mpr ⟨eq,hj⟩)
    next h =>
      have hJ : J ⊆ live f b s J := fun i hi => by_contra fun hh => h ⟨i,hi,hh⟩
      exact ⟨hs,hJ,Subset.antisymm hJ (filter_subset _ _),Iff.rfl⟩

/-- Total forbidden mass, counting a point once per violated block. -/
def mass (s : Finset X) (J : Finset I) :=
  ∑ i ∈ J, (s.filter fun x => f i x = b i).card

/-- A strict union bound or one consistent pair of forbidden systems. -/
def Test (s : Finset X) (J : Finset I) : Prop :=
  mass f b s J < s.card ∨
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ ∃ x ∈ s, f i x = b i ∧ f j x = b j

omit [DecidableEq I] in
theorem test_iff (s : Finset X) (J : Finset I) (hm : mass f b s J ≤ s.card) :
    Good f b s J ↔ Test f b s J := by
  let hits (x : X) := J.filter fun i => f i x = b i
  have total : mass f b s J = ∑ x ∈ s, (hits x).card := by
    simp only [mass, hits, card_filter]
    rw [sum_comm]
  have bound : (∑ _ ∈ s, (1 : ℕ)) = s.card := by simp
  constructor
  · rintro ⟨x,hx,hg⟩
    by_cases over : ∃ y ∈ s, 1 < (hits y).card
    · obtain ⟨y,hy,hc⟩ := over
      obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hc
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨hj,hf⟩ := mem_filter.mp hj
      exact .inr ⟨i,hi,j,hj,hne,y,hy,he,hf⟩
    · left
      rw [total, ← bound]
      apply sum_lt_sum (fun y hy => le_of_not_gt fun hh => over ⟨y,hy,hh⟩)
      have he : hits x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact (hg i (mem_filter.mp hi).1) (mem_filter.mp hi).2
      exact ⟨x,hx,by simp [he]⟩
  · intro ht
    by_contra hn
    have pos (x : X) (hx : x ∈ s) : 1 ≤ (hits x).card := by
      apply card_pos.mpr
      by_contra he
      exact hn ⟨x,hx,fun i hi hbi => he ⟨i,mem_filter.mpr ⟨hi,hbi⟩⟩⟩
    rcases ht with lt | ⟨i,hi,j,hj,hne,x,hx,he,hf⟩
    · exact (not_lt_of_ge (bound.symm.le.trans ((sum_le_sum pos).trans total.symm.le))) lt
    · have strict : 1 < (hits x).card :=
        one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,j,mem_filter.mpr ⟨hj,hf⟩,hne⟩
      have := sum_lt_sum pos ⟨x,hx,strict⟩
      rw [bound, ← total] at this
      exact (not_lt_of_ge hm) this

/-- Exact decision on the residual system. The hypothesis is on surviving
constraints, so an arbitrary number of one-bit tests may have been eliminated. -/
theorem four_test (two : ∀ y : Y, y + y = 0)
    (s : Finset X) (J : Finset I) (hs : Slice s) (h : (reduce f b s J).2.card ≤ 4) :
    Good f b s J ↔ Test f b (reduce f b s J).1 (reduce f b s J).2 := by
  obtain ⟨haf,_,hred,hgood⟩ := reduction f b s J hs
  let t := (reduce f b s J).1
  let K := (reduce f b s J).2
  refine hgood.trans (test_iff f b t K ?_)
  have small (i : I) (hi : i ∈ K) :
      4 * (t.filter fun x => f i x = b i).card ≤ t.card := by
    have hmem : i ∈ live f b t K := hred ▸ hi
    obtain ⟨_,hc,hb⟩ := mem_filter.mp hmem
    exact quarter two haf (f i) _ hb hc
  have key : 4 * mass f b t K ≤ 4 * t.card := by
    unfold mass
    rw [mul_sum]
    apply (sum_le_sum small).trans
    simpa [K] using Nat.mul_le_mul_right t.card h
  omega

/-- A sufficient input bound on image sizes. -/
theorem initial_test (two : ∀ y : Y, y + y = 0) (s : Finset X) (J : Finset I)
    (hs : Slice s) (h : (live f b s J).card ≤ 4) :
    Good f b s J ↔ Test f b (reduce f b s J).1 (reduce f b s J).2 :=
  four_test f b two s J hs ((card_le_card (reduction f b s J hs).2.1).trans h)

/-- For spectral blocks the budget is the sum of degree times multiplicity.
The only input about the restriction maps needed here is an image-size bound. -/
theorem budget_test (two : ∀ y : Y, y + y = 0) (s : Finset X) (J : Finset I)
    (hs : Slice s) (t : I → ℕ) (budget : ∑ i ∈ J, t i ≤ 9)
    (images : ∀ i ∈ J, (s.image (f i)).card ≤ 2 ^ t i) :
    Good f b s J ↔ Test f b (reduce f b s J).1 (reduce f b s J).2 := by
  apply initial_test f b two s J hs
  have cost (i : I) (hi : i ∈ live f b s J) : 2 ≤ t i := by
    obtain ⟨hi,hc,_⟩ := mem_filter.mp hi
    have hh := hc.trans_le (images i hi)
    by_contra! hn
    rcases (show t i = 0 ∨ t i = 1 by omega) with h | h <;> simp [h] at hh
  have le : (∑ _ ∈ live f b s J, (2 : ℕ)) ≤ 9 := by
    apply (sum_le_sum cost).trans
    exact (sum_le_sum_of_subset (filter_subset _ _)).trans budget
  simp at le
  omega

#print axioms budget_test
#print axioms reduction
#print axioms test_iff
#print axioms four_test
#print axioms initial_test

end ForcedModFour
