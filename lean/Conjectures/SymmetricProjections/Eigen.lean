import Conjectures.SymmetricProjections.MaxPoints
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The case of a constant maximum

If the maximum of `g - ⟪cen g u, ·⟫` on the equator `u^⊥` does not depend on `u` in an open set,
then the operator `Cop q u` is a multiple of the identity of `u^⊥` in this set (Proposition 6 of the
written proof, `Data.const_scalar` in `ConstMax.lean`). This file contains the linear algebra and
the points of differentiability. The operator is Lipschitz in `u`, so Rademacher's theorem gives
points of differentiability. At such a point the maximum points on a nearby equator that lie in the
top eigenspace lead to a contradiction if there are two different eigenvalues.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The operator `C` is a multiple of the identity on `u^⊥`. The condition is stated as an equation
between continuous functions of `u` and `C`. -/
def Scal (C : E →L[ℝ] E) (u : E) : Prop :=
  ∀ a b, ⟪C (P u a), P u a⟫ * ‖P u b‖ ^ 2 = ⟪C (P u b), P u b⟫ * ‖P u a‖ ^ 2

/-- A nonnegative quadratic form vanishes on the vectors where its value is zero. -/
lemma quad_zero {C : E →L[ℝ] E} (hC : ∀ a b, ⟪C a, b⟫ = ⟪a, C b⟫) {u x : E} {l : ℝ}
    (hx : ⟪u, x⟫ = 0) (h : ∀ z, ⟪u, z⟫ = 0 → ⟪C z, z⟫ ≤ l * ‖z‖ ^ 2)
    (h0 : ⟪C x, x⟫ = l * ‖x‖ ^ 2) {y : E} (hy : ⟪u, y⟫ = 0) : ⟪C x, y⟫ = l * ⟪x, y⟫ := by
  have key : 2 * (⟪C x, y⟫ - l * ⟪x, y⟫) = 0 := by
    refine lin_zero (b := l * ‖y‖ ^ 2 - ⟪C y, y⟫) fun s => ?_
    have h1 := h (x + s • y) (by rw [inner_add_right, inner_smul_right, hx, hy]; ring)
    have h2 : ⟪C y, x⟫ = ⟪C x, y⟫ := by rw [hC, real_inner_comm]
    rw [← real_inner_self_eq_norm_sq] at h1 h0 ⊢
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, h2, h0, real_inner_comm x y] at h1
    nlinarith
  linarith

/-- An eigenvector on `u^⊥` with the largest eigenvalue. -/
lemma exists_top (hE : 3 ≤ Module.finrank ℝ E) {C : E →L[ℝ] E}
    (hC : ∀ a b, ⟪C a, b⟫ = ⟪a, C b⟫) {u : E} (hu : ‖u‖ = 1) (hCu : C u = 0) :
    ∃ x : E, ∃ l : ℝ, ‖x‖ = 1 ∧ ⟪u, x⟫ = 0 ∧ C x = l • x ∧
      ∀ z, ⟪u, z⟫ = 0 → ⟪C z, z⟫ ≤ l * ‖z‖ ^ 2 := by
  obtain ⟨a, ha, hua, -⟩ := exists_unit_orth hE u u
  have hc : IsCompact (Metric.sphere (0 : E) 1 ∩ {x | ⟪u, x⟫ = 0}) :=
    (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨x, ⟨hx, hux⟩, h⟩ := hc.exists_isMaxOn ⟨a, by simpa using ha, hua⟩
    (f := fun x => ⟪C x, x⟫) (by fun_prop)
  have hx1 : ‖x‖ = 1 := by simpa using hx
  have hmax : ∀ z, ⟪u, z⟫ = 0 → ⟪C z, z⟫ ≤ ⟪C x, x⟫ * ‖z‖ ^ 2 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have h1 : ⟪C (‖z‖⁻¹ • z), ‖z‖⁻¹ • z⟫ ≤ ⟪C x, x⟫ :=
        h ⟨by simpa using norm_normalize hz0, by
          simp only [mem_ofPred_eq]; rw [inner_smul_right, hz, mul_zero]⟩
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← sq,
        inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
      linarith
  refine ⟨x, ⟪C x, x⟫, hx1, hux, ?_, hmax⟩
  refine ext_inner_right ℝ fun y => ?_
  have h1 : ⟪C x, u⟫ = 0 := by rw [hC, hCu, inner_zero_right]
  have h2 := quad_zero hC hux hmax (by rw [hx1]; ring) (inner_P hu y)
  have e : y = P u y + ⟪u, y⟫ • u := by simp [P]
  rw [e, inner_add_right, inner_add_right, h2, inner_smul_right, inner_smul_right, h1,
    inner_smul_left, inner_smul_left, real_inner_comm u x, hux]
  simp

lemma scal_iff (hE : 3 ≤ Module.finrank ℝ E) {C : E →L[ℝ] E}
    (hC : ∀ a b, ⟪C a, b⟫ = ⟪a, C b⟫) {u : E} (hu : ‖u‖ = 1) (hCu : C u = 0) :
    Scal C u ↔ ∃ l : ℝ, ∀ a, ⟪u, a⟫ = 0 → C a = l • a := by
  constructor
  · intro h
    obtain ⟨x, l, hx, hux, hCx, -⟩ := exists_top hE hC hu hCu
    have h1 : ∀ z, ⟪u, z⟫ = 0 → ⟪C z, z⟫ = l * ‖z‖ ^ 2 := by
      intro z hz
      have := h z x
      rw [P_of_orth hz, P_of_orth hux, hCx, inner_smul_left, real_inner_self_eq_norm_sq, hx] at this
      simpa using this
    refine ⟨l, fun a ha => ext_inner_right ℝ fun y => ?_⟩
    have h2 := quad_zero hC ha (fun z hz => (h1 z hz).le) (h1 a ha) (inner_P hu y)
    have e : y = P u y + ⟪u, y⟫ • u := by simp [P]
    have h3 : ⟪C a, u⟫ = 0 := by rw [hC, hCu, inner_zero_right]
    rw [e, inner_add_right, inner_add_right, h2, inner_smul_right, inner_smul_right, h3,
      inner_smul_left, inner_smul_left, real_inner_comm u a, ha]
    simp
  · rintro ⟨l, hl⟩ a b
    rw [hl _ (inner_P hu a), hl _ (inner_P hu b), inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring

/-- If the operator is not scalar, then there are two different eigenvalues. -/
lemma exists_two (hE : 3 ≤ Module.finrank ℝ E) {C : E →L[ℝ] E}
    (hC : ∀ a b, ⟪C a, b⟫ = ⟪a, C b⟫) {u : E} (hu : ‖u‖ = 1) (hCu : C u = 0) (h : ¬ Scal C u) :
    ∃ x v : E, ∃ l l' : ℝ, l' < l ∧ ‖x‖ = 1 ∧ ⟪u, x⟫ = 0 ∧ C x = l • x ∧
      (∀ z, ⟪u, z⟫ = 0 → ⟪C z, z⟫ ≤ l * ‖z‖ ^ 2) ∧ ON u v ∧ C v = l' • v := by
  obtain ⟨x, l, hx, hux, hCx, hl⟩ := exists_top hE hC hu hCu
  obtain ⟨v, m, hv, huv, hCv, hm⟩ := exists_top hE (C := -C)
    (fun a b => by simp [hC]) hu (by simp [hCu])
  have hCv' : C v = (-m) • v := by
    rw [neg_smul, ← hCv]; simp
  refine ⟨x, v, l, -m, ?_, hx, hux, hCx, hl, ⟨hu, hv, huv⟩, hCv'⟩
  by_contra! hle
  refine h ((scal_iff hE hC hu hCu).2 ⟨l, fun a ha => ?_⟩)
  have h1 : ∀ z, ⟪u, z⟫ = 0 → ⟪C z, z⟫ = l * ‖z‖ ^ 2 := by
    intro z hz
    refine le_antisymm (hl z hz) ?_
    have h2 := hm z hz
    simp only [neg_apply, inner_neg_left] at h2
    nlinarith [sq_nonneg ‖z‖]
  refine ext_inner_right ℝ fun y => ?_
  have h2 := quad_zero hC ha (fun z hz => (h1 z hz).le) (h1 a ha) (inner_P hu y)
  have e : y = P u y + ⟪u, y⟫ • u := by simp [P]
  have h3 : ⟪C a, u⟫ = 0 := by rw [hC, hCu, inner_zero_right]
  rw [e, inner_add_right, inner_add_right, h2, inner_smul_right, inner_smul_right, h3,
    inner_smul_left, inner_smul_left, real_inner_comm u a, ha]
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- The set of maximum points meets every eigenspace of `Cop q u` in every closed half-space, if
all maximum points are eigenvectors (Lemma 5 of the written proof). -/
lemma top_point {g : E → ℝ} {C : E →L[ℝ] E} (hC : ∀ a b, ⟪C a, b⟫ = ⟪a, C b⟫)
    (hE : 3 ≤ Module.finrank ℝ E) {u : E} (irr : Irr (Gam g u) u) (hex : ∃ x, MaxPt g u x)
    {ν : E → ℝ} (hN : ∀ x, MaxPt g u x → C x = ν x • x) {l : ℝ} {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hux₀ : ⟪u, x₀⟫ = 0) (hCx₀ : C x₀ = l • x₀) (e : E) :
    ∃ x, MaxPt g u x ∧ C x = l • x ∧ ⟪e, x⟫ ≤ 0 := by
  obtain ⟨x₁, hx₁⟩ := hex
  have hx₁0 : x₁ ≠ 0 := by rw [← norm_ne_zero_iff, hx₁.hx]; exact one_ne_zero
  have cone : ∀ w, ⟪u, w⟫ = 0 → (∀ x, MaxPt g u x → 0 ≤ ⟪w, x⟫) → w = 0 := fun w hw h =>
    irr.cone hE (X := {x | MaxPt g u x}) (fun φ hφ x hx => MaxPt.map hx hφ) hx₁ hx₁0 hx₁.hux hw h
  let W : Submodule ℝ E :=
    { carrier := {y | C y = l • y ∧ ⟪u, y⟫ = 0}
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1, smul_add],
        by rw [inner_add_right, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨by simp, inner_zero_right _⟩
      smul_mem' := fun c a ha => ⟨by rw [map_smul, ha.1, smul_comm],
        by rw [inner_smul_right, ha.2, mul_zero]⟩ }
  have horth : ∀ x, MaxPt g u x → x ∉ W → ∀ y ∈ W, ⟪y, x⟫ = 0 := by
    intro x hx hxW y hy
    have h1 := hC y x
    rw [hy.1, hN x hx, inner_smul_left, inner_smul_right, conj_trivial] at h1
    have h2 : l - ν x ≠ 0 := fun h => hxW ⟨by rw [hN x hx, ← sub_eq_zero.1 h], hx.hux⟩
    have h3 : (l - ν x) * ⟪y, x⟫ = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left h2
  by_contra! hcon
  -- the component of `e` in `W`
  set w := W.starProjection e
  have hwW : w ∈ W := W.starProjection_apply_mem e
  have hwe : ∀ x ∈ W, ⟪w, x⟫ = ⟪e, x⟫ := fun x hx => by
    have := W.starProjection_inner_eq_zero e x hx
    rw [inner_sub_left] at this
    linarith
  have hw0 : w = 0 := cone w hwW.2 fun x hx => by
    by_cases hxW : x ∈ W
    · rw [hwe x hxW]; exact (hcon x hx hxW.1).le
    · rw [horth x hx hxW w hwW]
  refine hx₀ (cone x₀ hux₀ fun x hx => ?_)
  by_cases hxW : x ∈ W
  · have h1 := hcon x hx hxW.1
    rw [← hwe x hxW, hw0, inner_zero_left] at h1
    exact absurd h1 (lt_irrefl _)
  · rw [horth x hx hxW x₀ ⟨hCx₀, hux₀⟩]

end SymmetricProjections
