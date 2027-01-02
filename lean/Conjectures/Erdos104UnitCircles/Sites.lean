import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Unit circles and sites in the complex plane
-/

open ComplexConjugate

namespace Erdos104UnitCircles

/-- The distance condition in isotropic coordinates. -/
lemma norm_sub_eq_one_iff {c p : ℂ} : ‖c - p‖ = 1 ↔ (c - p) * (conj c - conj p) = 1 := by
  rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [norm_nonneg (c - p)]

/-- Three sites with different coordinates have at most one center. -/
lemma center_unique {L : Type*} [Field L] {a b : Fin 3 → L}
    (ha : ∀ i i', i ≠ i' → a i ≠ a i' ∧ b i ≠ b i') {z w z' w' : L}
    (h : ∀ i, (z - a i) * (w - b i) = 1) (h' : ∀ i, (z' - a i) * (w' - b i) = 1) :
    z = z' ∧ w = w' := by
  have e0 := h 0; have e1 := h 1; have e2 := h 2
  have f0 := h' 0; have f1 := h' 1; have f2 := h' 2
  have hn : (a 1 - a 0) * (a 2 - a 0) * (b 2 - b 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ha 1 0 (by decide)).1)
      (sub_ne_zero.mpr (ha 2 0 (by decide)).1)) (sub_ne_zero.mpr (ha 2 1 (by decide)).2)
  have k : (z - a 0) * ((a 1 - a 0) * (b 2 - b 0) - (a 2 - a 0) * (b 1 - b 0))
      = (a 1 - a 0) * (a 2 - a 0) * (b 2 - b 1) := by
    linear_combination (a 1 - a 2) * e0 + (a 2 - a 0) * e1 + (a 0 - a 1) * e2
  have k' : (z' - a 0) * ((a 1 - a 0) * (b 2 - b 0) - (a 2 - a 0) * (b 1 - b 0))
      = (a 1 - a 0) * (a 2 - a 0) * (b 2 - b 1) := by
    linear_combination (a 1 - a 2) * f0 + (a 2 - a 0) * f1 + (a 0 - a 1) * f2
  have hD : (a 1 - a 0) * (b 2 - b 0) - (a 2 - a 0) * (b 1 - b 0) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at k; exact hn k.symm
  have hz : z = z' := by
    have := mul_right_cancel₀ hD (k.trans k'.symm)
    linear_combination this
  subst hz
  have hz0 : z - a 0 ≠ 0 := left_ne_zero_of_mul (by rw [e0]; exact one_ne_zero)
  have := mul_left_cancel₀ hz0 (e0.trans f0.symm)
  exact ⟨rfl, by linear_combination this⟩

/-- Three distinct points lie on at most one unit circle. -/
lemma unit_center_unique {p : Fin 3 → ℂ} (hp : Function.Injective p) {c c' : ℂ}
    (h : ∀ i, ‖c - p i‖ = 1) (h' : ∀ i, ‖c' - p i‖ = 1) : c = c' :=
  (center_unique (b := fun i => conj (p i)) (fun _ _ hne => ⟨hp.ne hne, (starRingEnd ℂ).injective.ne (hp.ne hne)⟩)
    (fun i => norm_sub_eq_one_iff.mp (h i)) (fun i => norm_sub_eq_one_iff.mp (h' i))).1

lemma injective_three {α : Type*} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective ![x, y, z] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Two distinct points lie on at most two unit circles. -/
lemma two_centers {p p' : ℂ} (hne : p ≠ p') {T : Finset ℂ}
    (hT : ∀ c ∈ T, ‖c - p‖ = 1 ∧ ‖c - p'‖ = 1) : T.card ≤ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hcon
  have hinj := injective_three hxy hxz hyz
  have hmem : ∀ i, ![x, y, z] i ∈ T := by intro i; fin_cases i <;> assumption
  exact hne (unit_center_unique hinj (fun i => by rw [norm_sub_rev]; exact (hT _ (hmem i)).1)
    (fun i => by rw [norm_sub_rev]; exact (hT _ (hmem i)).2))

/-- Circles through two distinct points from given sets. -/
lemma card_le_of_pairs {A A' T : Finset ℂ}
    (h : ∀ c ∈ T, ∃ p ∈ A, ∃ p' ∈ A', p ≠ p' ∧ ‖c - p‖ = 1 ∧ ‖c - p'‖ = 1) :
    T.card ≤ 2 * (A.card * A'.card) := by
  classical
  choose! p hp p' hp' hne h1 h2 using h
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun c => (p c, p' c))
    (fun c hc => Finset.mem_product.mpr ⟨hp c hc, hp' c hc⟩) 2 fun b _ => ?_
  by_cases hb : b.1 = b.2
  · rw [Finset.filter_eq_empty_iff.mpr]
    · simp
    · rintro c hc rfl; exact hne c hc hb
  · refine two_centers hb fun c hc => ?_
    obtain ⟨hcT, rfl⟩ := Finset.mem_filter.mp hc
    exact ⟨h1 c hcT, h2 c hcT⟩

/-- The unit circle about `c` passes through three distinct points, one from each set. -/
def Spans (A : Fin 3 → Finset ℂ) (c : ℂ) : Prop :=
  ∃ p : Fin 3 → ℂ, Function.Injective p ∧ ∀ i, p i ∈ A i ∧ ‖c - p i‖ = 1

lemma Spans.exists_pair {A : Fin 3 → Finset ℂ} {c : ℂ} (h : Spans A c) {i j : Fin 3} (hij : i ≠ j) :
    ∃ p ∈ A i, ∃ p' ∈ A j, p ≠ p' ∧ ‖c - p‖ = 1 ∧ ‖c - p'‖ = 1 := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p i, (h i).1, p j, (h j).1, hp.ne hij, (h i).2, (h j).2⟩

end Erdos104UnitCircles
