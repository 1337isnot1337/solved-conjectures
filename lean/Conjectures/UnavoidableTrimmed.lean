import Conjectures.UnavoidableDensity
import Mathlib.Tactic.Choose

/-!
# Conditioning on the trimmed edge family

A prefix of length i uses the entries numbered 0 through i−1 in the
permutation. Entry j of the permutation is position j+1 in the branching
sequence, so the exponent is summed from i+1 through j+1.
-/

namespace UnavoidableTrimmed
open Finset UnavoidableGreedy UnavoidableConditional UnavoidablePrefixes UnavoidableDensity
open scoped Classical
noncomputable section

variable {r : ℕ} {Ω : Type*}
  {S B : Finset (Fin r → Ω)} {x : Fin r → Ω} {d E : ℝ}

private theorem step_rule {α : Type*} {V : Finset α} (P : Order V) {k : ℕ} (hk : k < V.card) :
    P.x (k+1) ∈ P.S (k+1) ∧ P.x (k+1) ∉ P.S k := by
  rw [(P.step k hk).2]
  exact ⟨mem_insert_self _ _,(mem_sdiff.mp (P.step k hk).1).2⟩

private theorem mem_step (P : Order (univ : Finset (Fin r))) (i : Fin r) :
    P.x (i.val+1) ∈ P.S (i.val+1) := by
  exact (step_rule P (k := i.val) (by simp)).1

private theorem inj (P : Order (univ : Finset (Fin r))) :
    Function.Injective (fun i : Fin r => P.x (i.val+1)) := by
  have h (i j : Fin r) (hij : i < j) : P.x (i.val+1) ≠ P.x (j.val+1) := by
    have hx := (step_rule P (k := j.val) (by simp)).2
    exact fun he => hx (he ▸ P.mono (show i.val+1 ≤ j.val from hij) (mem_step P i))
  intro i j he
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (h i j h' he).elim
  · exact h'
  exact (h j i h' he.symm).elim

/-- Turn the one-based order into a permutation of Fin r. -/
def perm (P : Order (univ : Finset (Fin r))) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj P))

private theorem mem_prefix (P : Order (univ : Finset (Fin r))) (i k : Fin r) :
    perm P k ∈ P.S i.val ↔ k < i := by
  constructor
  · intro h
    by_contra! hn
    exact (step_rule P (k := k.val) (by simp)).2
      (P.mono (show i.val ≤ k.val from hn) h)
  intro h
  exact P.mono (show k.val+1 ≤ i.val from h) (mem_step P k)

private theorem agree (P : Order (univ : Finset (Fin r))) (i : Fin r) (x y : Fin r → Ω) :
    initial (perm P) i y = initial (perm P) i x ↔
      project (P.S i.val) y = project (P.S i.val) x := by
  constructor
  · intro he
    funext t
    obtain ⟨k,rfl⟩ := (perm P).surjective t
    simpa only [initial,project,mem_prefix] using congrFun he k
  intro he
  funext k
  simpa only [initial,project,mem_prefix] using congrFun he (perm P k)

theorem prefix_point (P : Order (univ : Finset (Fin r))) (i j : Fin r) :
    conditional S (initial (perm P) i) x (fun y => y (perm P j) = x (perm P j)) =
      point S x (P.S i.val) (P.x (j.val+1)) := by
  have he : fiber S (initial (perm P) i) x = fiber S (project (P.S i.val)) x := by
    ext y
    simp only [fiber,mem_filter,agree]
  rw [point_eq_conditional,conditional,conditional,he]
  rfl

/-- A prefix probability depends only on the values on the prefix. -/
private theorem same {α T : Type*} {p : α → T} {z y : α} (he : p y = p z)
    (A : Finset α) (event : α → Prop) :
    conditional A p z event = conditional A p y event := by
  simp only [conditional,fiber,he]

/-- Bounds on the value observed at each outcome of a family control all
values, including values absent from the conditioning fiber. -/
private theorem every_value {α P : Type*} {p : α → P} {A : Finset α}
    {q : α → Ω} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ z ∈ A, conditional A p z (fun y => q y = q z) ≤ u)
    (z : α) (v : Ω) : conditional A p z (fun y => q y = v) ≤ u := by
  by_cases hex : ((fiber A p z).filter (fun y => q y = v)).Nonempty
  · obtain ⟨y,hy⟩ := hex
    obtain ⟨hf,hq⟩ := mem_filter.mp hy
    obtain ⟨ha,hp⟩ := mem_filter.mp hf
    rw [same hp,← hq]
    exact h y ha
  rw [conditional,not_nonempty_iff_eq_empty.mp hex,card_empty,Nat.cast_zero,zero_div]
  exact hu

/-- Preserve all point bounds with one permutation and a loss factor of
4r·r!. The surviving family has at least a 1/(4r!) share of the edges. -/
theorem trim (hr : 0 < r) (hs : S.Nonempty) {A : Finset (Fin r → Ω)}
    (ha : A ⊆ S) (hg : S.card ≤ 2*A.card) {u : Fin r → Fin r → ℝ}
    (hu : ∀ i j, i ≤ j → 0 ≤ u i j)
    (h : ∀ x ∈ A, ∃ π : Equiv.Perm (Fin r), ∀ i j : Fin r, i ≤ j →
      conditional S (initial π i) x (fun y => y (π j) = x (π j)) ≤ u i j) :
    ∃ π : Equiv.Perm (Fin r), ∃ B ⊆ S,
      B.Nonempty ∧ S.card ≤ 4*r.factorial*B.card ∧
      ∀ x ∈ B, ∀ i j : Fin r, i ≤ j → ∀ v : Ω,
        conditional B (initial π i) x (fun y => y (π j) = v) ≤
          ((4*r*r.factorial:ℕ):ℝ) * u i j := by
  have h' (x : Fin r → Ω) : ∃ π : Equiv.Perm (Fin r), x ∈ A → ∀ i j : Fin r, i ≤ j →
      conditional S (initial π i) x (fun y => y (π j) = x (π j)) ≤ u i j := by
    by_cases hx : x ∈ A
    · obtain ⟨π,hπ⟩ := h x hx
      exact ⟨π,fun _ => hπ⟩
    exact ⟨Equiv.refl _,fun he => (hx he).elim⟩
  choose order ho using h'
  obtain ⟨π,B,hb,hne,hsize,hπ⟩ := common_order hr hs ha hg order
  refine ⟨π,B,hb.trans ha,hne,hsize,?_⟩
  intro x _ i j hij v
  have hn := Nat.cast_nonneg (α := ℝ) (4*r*r.factorial)
  refine every_value (q := fun y : Fin r → Ω => y (π j))
    (mul_nonneg hn (hu i j hij)) ?_ x v
  intro z hz
  obtain ⟨he,ht⟩ := hπ z hz
  have hp := ho z (hb hz) i j hij
  rw [he] at hp
  exact (ht i _).trans (mul_le_mul_of_nonneg_left hp hn)

/-- Equation (4) with the density error from (3) and all finite losses.
Both i and j range over zero-based indices. -/
theorem trimmed [Fintype Ω] (hr : 2 ≤ r) (hn : 0 < Fintype.card Ω) (hs : S.Nonempty)
    (hd : 0 < d) (hd' : d ≤ 1) (he : 0 ≤ E)
    (ht : Real.log ((Fintype.card Ω:ℝ)^r / S.card) ≤ d * Real.log (Fintype.card Ω) + E) :
    ∃ π : Equiv.Perm (Fin r), ∃ B ⊆ S,
      B.Nonempty ∧ S.card ≤ 4*r.factorial*B.card ∧
      ∀ x ∈ B, ∀ i j : Fin r, i ≤ j → ∀ v : Ω,
        conditional B (initial π i) x (fun y => y (π j) = v) ≤
          ((4*r*r.factorial:ℕ):ℝ) * (errorFactor r E *
            (Fintype.card Ω:ℝ)^(-(∑ p ∈ Ioc i.val (j.val+1),
              branch r (d/((r:ℝ)-1)) (1-d) p))) := by
  obtain ⟨A,ha,hg,h⟩ := point_estimate (S := S) (by simpa using hr)
    hn hd hd' he (by simpa using ht)
  simp only [Fintype.card_fin] at h
  refine trim (by omega) hs ha hg (fun i j _ => ?_) ?_
  · exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  intro x hx
  obtain ⟨P,hp⟩ := h x hx
  refine ⟨perm P,fun i j hij => ?_⟩
  rw [prefix_point]
  exact hp i.val (j.val+1) (Nat.lt_succ_of_le hij) j.isLt

end
end UnavoidableTrimmed
