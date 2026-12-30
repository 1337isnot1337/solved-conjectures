import Conjectures.SymmetricProjections.Radon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The centroid map and its derivative

`Data g q r` says that `g` is homogeneous of degree 1 and odd, and that it is differentiable away
from the origin with a Lipschitz gradient `q`, in a quantitative form. For a unit vector `u` the
vector `cen g u` is the centroid of `g` on the equator `u^⊥`, and `Cop q u` is the derivative of
`cen g` at `u`, projected to `u^⊥`. The main result is `flow_estimate`, the first-order expansion of
`x ↦ g x - ⟪cen g u, x⟫` along a rotation of the equator (Lemmas 1 and 2 of the written proof).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The function `g` is homogeneous of degree 1 and odd, and `q` is its gradient. The estimate
`est` is a quantitative form of the property that `g` is of class `C^{1,1}` on the unit sphere. -/
structure Data (g : E → ℝ) (q : E → E) (r : ℝ) : Prop where
  hom : ∀ (t : ℝ) x, g (t • x) = t * g x
  qhom : ∀ t : ℝ, t ≠ 0 → ∀ x, q (t • x) = q x
  q0 : q 0 = 0
  r0 : 0 ≤ r
  est : ∀ x y, ‖x‖ = 1 → |g y - ⟪q x, y⟫| ≤ r * (‖y‖ - ⟪x, y⟫)

/-- The defect in the Cauchy–Schwarz inequality is at most half of the squared distance. -/
lemma defect_le {x : E} (hx : ‖x‖ = 1) (y : E) : ‖y‖ - ⟪x, y⟫ ≤ ‖y - x‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, hx, real_inner_comm]
  nlinarith [sq_nonneg (‖y‖ - 1)]

lemma norm_normalize_sub_le {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hx' := norm_pos_iff.2 hx
  have hy' := norm_pos_iff.2 hy
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • ((x - y) + (‖y‖ - ‖x‖) • (‖y‖⁻¹ • y)) := by
    rw [smul_add, smul_sub, smul_smul (‖y‖ - ‖x‖), smul_smul ‖x‖⁻¹ (_ * _),
      show ‖x‖⁻¹ * ((‖y‖ - ‖x‖) * ‖y‖⁻¹) = ‖x‖⁻¹ - ‖y‖⁻¹ by field_simp, sub_smul]
    abel
  rw [e, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hx'.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_normalize hy, mul_one, Real.norm_eq_abs, two_mul]
  refine add_le_add_right ?_ _
  rw [norm_sub_rev]
  exact abs_norm_sub_norm_le y x

/-- A bounded function that is continuous away from the origin becomes continuous after
multiplication by a continuous function that vanishes at the origin. -/
lemma continuous_bdd_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → ℝ}
    {Ψ : E → F} {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (hφ : ∀ x, x ≠ 0 → ContinuousAt φ x)
    (hΨ : Continuous Ψ) (h0 : Ψ 0 = 0) : Continuous fun x => φ x • Ψ x := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : Filter.Tendsto (fun x => M * ‖Ψ x‖) (nhds 0) (nhds 0) := by
      have : Continuous fun x => M * ‖Ψ x‖ := by fun_prop
      simpa [h0] using this.tendsto 0
    rw [ContinuousAt, h0, smul_zero]
    refine squeeze_zero_norm (fun x => ?_) h1
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  · exact (hφ x hx).smul hΨ.continuousAt

namespace Data

variable {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
include hd

lemma g_zero : g 0 = 0 := by simpa using hd.hom 0 0

lemma g_eq (x : E) : g x = ⟪q x, x⟫ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hd.g_zero]
  · have hx' := norm_pos_iff.2 hx
    have h := hd.est (‖x‖⁻¹ • x) x (norm_normalize hx)
    rw [hd.qhom _ (by positivity), inner_smul_left, real_inner_self_eq_norm_sq] at h
    have : ‖x‖ - (starRingEnd ℝ) ‖x‖⁻¹ * ‖x‖ ^ 2 = 0 := by
      simp only [conj_trivial]; field_simp; ring
    rw [this, mul_zero] at h
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))

/-- The first-order expansion of `g`. -/
lemma g_expand {x : E} (hx : x ≠ 0) (y : E) :
    |g y - g x - ⟪q x, y - x⟫| ≤ r * ‖y - x‖ ^ 2 / (2 * ‖x‖) := by
  have hx' := norm_pos_iff.2 hx
  have h := hd.est (‖x‖⁻¹ • x) y (norm_normalize hx)
  rw [hd.qhom _ (by positivity), inner_smul_left] at h
  rw [hd.g_eq x, inner_sub_right]
  have e : g y - ⟪q x, x⟫ - (⟪q x, y⟫ - ⟪q x, x⟫) = g y - ⟪q x, y⟫ := by ring
  rw [e]
  refine h.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd.r0
  simp only [conj_trivial]
  rw [le_div_iff₀ (by positivity), norm_sub_sq_real, real_inner_comm x y]
  field_simp
  nlinarith [sq_nonneg (‖y‖ - ‖x‖)]

lemma q_lip_unit {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖q x - q y‖ ≤ 3 * r * ‖x - y‖ := by
  have hr := hd.r0
  rcases eq_or_ne (q x - q y) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have key : ∀ z, |⟪q x - q y, z⟫| ≤ r * (‖z - x‖ ^ 2 / 2) + r * (‖z - y‖ ^ 2 / 2) := by
    intro z
    have h1 := (hd.est x z hx).trans (mul_le_mul_of_nonneg_left (defect_le hx z) hr)
    have h2 := (hd.est y z hy).trans (mul_le_mul_of_nonneg_left (defect_le hy z) hr)
    rw [inner_sub_left]
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  set s := ‖x - y‖
  set d := q x - q y
  have hd' := norm_pos_iff.2 h0
  rcases eq_or_ne s 0 with hs | hs
  · have : x = y := sub_eq_zero.1 (norm_eq_zero.1 hs)
    exact absurd (by simp [d, this]) h0
  have hs' : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs)
  have h1 := (abs_le.1 (key y)).1
  have h2 := (abs_le.1 (key (y + s • (‖d‖⁻¹ • d)))).2
  have h3 : ‖s • (‖d‖⁻¹ • d)‖ = s := by
    rw [norm_smul, norm_normalize h0, mul_one, Real.norm_of_nonneg hs'.le]
  have h4 : ‖y + s • (‖d‖⁻¹ • d) - x‖ ≤ 2 * s := by
    have : y + s • (‖d‖⁻¹ • d) - x = (y - x) + s • (‖d‖⁻¹ • d) := by abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [h3, norm_sub_rev]; linarith
  have h5 : ⟪d, y + s • (‖d‖⁻¹ • d)⟫ = ⟪d, y⟫ + s * ‖d‖ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [h5, add_sub_cancel_left, h3] at h2
  rw [sub_self, norm_zero, norm_sub_rev] at h1
  have h6 : ‖y + s • (‖d‖⁻¹ • d) - x‖ ^ 2 ≤ (2 * s) ^ 2 := by gcongr
  have h7 : s * ‖d‖ ≤ s * (3 * r * s) := by
    have := mul_le_mul_of_nonneg_left h6 hr
    change -(r * (s ^ 2 / 2) + _) ≤ _ at h1
    nlinarith
  exact le_of_mul_le_mul_left h7 hs'

lemma q_normalize {x : E} (hx : x ≠ 0) : q (‖x‖⁻¹ • x) = q x :=
  hd.qhom _ (inv_ne_zero (norm_ne_zero_iff.2 hx)) x

lemma q_lip {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖q x - q y‖ ≤ 6 * r * ‖x - y‖ / ‖x‖ := by
  rw [← hd.q_normalize hx, ← hd.q_normalize hy]
  refine (hd.q_lip_unit (norm_normalize hx) (norm_normalize hy)).trans ?_
  have := mul_le_mul_of_nonneg_left (norm_normalize_sub_le hx hy)
    (by linarith [hd.r0] : 0 ≤ 3 * r)
  refine this.trans (le_of_eq (by ring))

lemma q_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖q x‖ ≤ M := by
  by_cases h : ∃ e : E, e ≠ 0
  · obtain ⟨e, he⟩ := h
    have hr := hd.r0
    refine ⟨‖q e‖ + 6 * r, by positivity, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hd.q0, norm_zero]; positivity
    · have h1 := hd.q_lip_unit (norm_normalize hx) (norm_normalize he)
      rw [hd.q_normalize hx, hd.q_normalize he] at h1
      have h2 : ‖‖x‖⁻¹ • x - ‖e‖⁻¹ • e‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_normalize hx, norm_normalize he]; norm_num
      have h3 := norm_sub_norm_le (q x) (q e)
      nlinarith
  · push Not at h
    exact ⟨0, le_rfl, fun x => by rw [h x, hd.q0, norm_zero]⟩

lemma q_continuousAt {x : E} (hx : x ≠ 0) : ContinuousAt q x := by
  have hx' := norm_pos_iff.2 hx
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun y => 6 * r * ‖x - y‖ / ‖x‖) (nhds x) (nhds 0) := by
    have : Continuous fun y => 6 * r * ‖x - y‖ / ‖x‖ := by fun_prop
    simpa using this.tendsto x
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  rw [norm_sub_rev]
  exact hd.q_lip hx hy

lemma q_smul_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : E → F}
    (hΨ : Continuous Ψ) (h0 : Ψ 0 = 0) (a : E) : Continuous fun x => ⟪q x, a⟫ • Ψ x := by
  obtain ⟨M, -, hM⟩ := hd.q_bdd
  refine continuous_bdd_smul (M := M * ‖a‖) (fun x => ?_) (fun x hx => ?_) hΨ h0
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  · exact (hd.q_continuousAt hx).inner continuousAt_const

lemma g_continuous : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨M, -, hM⟩ := hd.q_bdd
    rw [ContinuousAt, hd.g_zero]
    have h1 : Filter.Tendsto (fun x : E => M * ‖x‖) (nhds 0) (nhds 0) := by
      have : Continuous fun x : E => M * ‖x‖ := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero_norm (fun x => ?_) h1
    rw [hd.g_eq, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  · have : g = fun x => ⟪q x, x⟫ := funext hd.g_eq
    rw [this]
    exact (hd.q_continuousAt hx).inner continuousAt_id

end Data

/-! ### The centroid map -/

variable [MeasurableSpace E] [BorelSpace E]

open Classical in
/-- The constant of the second moments of the unit ball. -/
noncomputable def mc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  if h : 0 < Module.finrank ℝ E then (second_moment (E := E) h).choose else 1

lemma mc_pos : 0 < mc E := by
  unfold mc
  split_ifs with h
  · exact (second_moment (E := E) h).choose_spec.1
  · exact one_pos

lemma mc_spec (a b : E) : ∫ y, ⟪y, a⟫ * ⟪y, b⟫ ∂bm E = mc E * ⟪a, b⟫ := by
  unfold mc
  split_ifs with h
  · exact (second_moment (E := E) h).choose_spec.2 a b
  · have : Subsingleton E := (Module.finrank_zero_iff (R := ℝ)).1 (by omega)
    rw [Subsingleton.elim a 0]; simp

/-- The centroid of `g` on the equator `u^⊥`. -/
noncomputable def cen (g : E → ℝ) (u : E) : E := (mc E)⁻¹ • ∫ y, g (P u y) • P u y ∂bm E

lemma cen_inner {g : E → ℝ} (hg : Continuous g) (u x : E) :
    ⟪cen g u, x⟫ = (mc E)⁻¹ * ∫ y, g (P u y) * ⟪P u y, x⟫ ∂bm E := by
  have hP := continuous_P u
  rw [cen, inner_smul_left, conj_trivial, real_inner_comm,
    ← integral_inner (bm_integrable (by fun_prop))]
  simp_rw [inner_smul_right, real_inner_comm x]

/-- The centroid of `g ∘ φ` on the equator `u^⊥`. -/
lemma cen_map {g : E → ℝ} (hg : Continuous g) (φ : Q E) (u x : E) :
    ⟪cen g (φ u), φ x⟫ = (mc E)⁻¹ * ∫ y, g (φ (P u y)) * ⟪P u y, x⟫ ∂bm E := by
  rw [cen_inner hg, ← bm_comp φ fun y => g (P (φ u) y) * ⟪P (φ u) y, φ x⟫]
  simp_rw [P_map, Q_inner]

/-- The derivative of the centroid map, as an operator on `E` with values in `u^⊥`. -/
noncomputable def Cop (q : E → E) (u : E) : E →L[ℝ] E :=
  -(mc E)⁻¹ • ∫ y, ⟪q (P u y), u⟫ • (innerSL ℝ (P u y)).smulRight (P u y) ∂bm E

lemma continuous_dyad : Continuous fun z : E => (innerSL ℝ z).smulRight z :=
  continuous_clm_apply.2 fun a => by
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]; fun_prop

namespace Data

variable {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
include hd

lemma Cop_integrable (u : E) :
    Integrable (fun y => ⟪q (P u y), u⟫ • (innerSL ℝ (P u y)).smulRight (P u y)) (bm E) :=
  bm_integrable ((hd.q_smul_continuous continuous_dyad (by ext; simp) u).comp (continuous_P u))

lemma Cop_inner (u a b : E) : ⟪Cop q u a, b⟫ =
    -((mc E)⁻¹ * ∫ y, ⟪q (P u y), u⟫ * (⟪P u y, a⟫ * ⟪P u y, b⟫) ∂bm E) := by
  have h1 := hd.Cop_integrable u
  rw [Cop, smul_apply, ContinuousLinearMap.integral_apply h1,
    inner_smul_left, conj_trivial, real_inner_comm, ← integral_inner (h1.apply_continuousLinearMap a)]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_right, real_inner_comm b, neg_mul]

lemma Cop_symm (u a b : E) : ⟪Cop q u a, b⟫ = ⟪a, Cop q u b⟫ := by
  rw [hd.Cop_inner, real_inner_comm, hd.Cop_inner]
  simp_rw [mul_comm ⟪P u _, a⟫]

lemma Cop_self {u : E} (hu : ‖u‖ = 1) : Cop q u u = 0 := by
  refine ext_inner_right ℝ fun b => ?_
  rw [hd.Cop_inner]
  simp [real_inner_comm u, inner_P hu]

lemma Cop_orth {u : E} (hu : ‖u‖ = 1) (a : E) : ⟪u, Cop q u a⟫ = 0 := by
  rw [← hd.Cop_symm, hd.Cop_self hu, inner_zero_left]

lemma Cop_map (φ : Q E) (u a b : E) : ⟪Cop q (φ u) (φ a), φ b⟫ =
    -((mc E)⁻¹ * ∫ y, ⟪q (φ (P u y)), φ u⟫ * (⟪P u y, a⟫ * ⟪P u y, b⟫) ∂bm E) := by
  rw [hd.Cop_inner, ← bm_comp φ fun y =>
    ⟪q (P (φ u) y), φ u⟫ * (⟪P (φ u) y, φ a⟫ * ⟪P (φ u) y, φ b⟫)]
  simp_rw [P_map, Q_inner]

end Data

end SymmetricProjections
