import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Separation.Connected
import Conjectures.BukhZeroSumSphere.Moments

/-!
# Averages at a fixed inner product

`perp x z` is the normalized component of `z` perpendicular to a unit vector `x`. When `z` is
uniform on the sphere it is uniform on the unit sphere of the hyperplane perpendicular to `x`.
Averaging a function over `t x + √(1 - t ^ 2) perp x z` gives the mean over the unit vectors with
inner product `t` with `x`.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized component of `z` perpendicular to the unit vector `x`. -/
def perp (x z : E) : E := ‖z - ⟪x, z⟫ • x‖⁻¹ • (z - ⟪x, z⟫ • x)

theorem inner_perp {x : E} (hx : ‖x‖ = 1) (z : E) : ⟪x, perp x z⟫ = 0 := by
  rw [perp, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
  ring

/-- The point at inner product `t` with `x` in the direction of `perp x z`. -/
def tilt (t : ℝ) (x z : E) : E := t • x + √(1 - t ^ 2) • perp x z

theorem norm_tilt {t : ℝ} (ht : |t| ≤ 1) {x z : E} (hx : ‖x‖ = 1) (h : ‖perp x z‖ = 1) :
    ‖tilt t x z‖ = 1 := by
  have h1 : ‖tilt t x z‖ ^ 2 = 1 := by
    rw [tilt, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      inner_perp hx, hx, h, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sq_sqrt (by nlinarith [abs_le.mp ht])]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

theorem inner_tilt (t : ℝ) {x : E} (hx : ‖x‖ = 1) (z : E) : ⟪x, tilt t x z⟫ = t := by
  rw [tilt, inner_add_right, inner_smul_right, inner_smul_right, inner_perp hx,
    real_inner_self_eq_norm_sq, hx]
  ring

variable [FiniteDimensional ℝ E]

theorem act_perp (g : O E) (x z : E) : act g (perp x z) = perp (act g x) (act g z) := by
  simp only [perp, act_smul, act_sub, inner_act]
  rw [← act_smul, ← act_sub, norm_act]

theorem act_tilt (t : ℝ) (g : O E) (x z : E) :
    act g (tilt t x z) = tilt t (act g x) (act g z) := by
  simp only [tilt, act_add, act_smul, act_perp]

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] in
theorem measurable_perp : Measurable fun y : E × E => perp y.1 y.2 := by
  unfold perp; fun_prop

omit [Nontrivial E] in
theorem measurable_tilt (t : ℝ) : Measurable fun y : E × E => tilt t y.1 y.2 :=
  (measurable_fst.const_smul t).add (measurable_perp.const_smul _)

/-- A point of the sphere has probability zero in dimension at least two. -/
theorem sph_singleton (hd : 2 ≤ finrank ℝ E) (x : E) : sph E {x} = 0 := by
  by_cases hx : ‖x‖ = 1
  · by_contra h
    have h1 : (Metric.sphere (0 : E) 1).Infinite := by
      refine IsPreconnected.infinite_of_nontrivial (isPreconnected_sphere ?_ (0 : E) 1) ⟨x, by simpa using hx, -x,
        by simpa using hx, ?_⟩
      · rw [← finrank_eq_rank]; exact_mod_cast hd
      · intro h2
        have h3 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 2 [h2]; exact add_neg_cancel x
        have h4 : x = 0 := (smul_eq_zero.mp h3).resolve_left two_ne_zero
        simp [h4] at hx
    have h2 := h1.meas_eq_top (μ := sph E) ⟨sph E {x}, h, fun y hy => ?_⟩
    · exact measure_ne_top _ _ h2
    · obtain ⟨k, hk, -⟩ := exists_act_eq (p := x) (p' := y) (by rw [hx]; simpa using hy.symm)
      rw [← (mp_sph k).measure_preimage (measurableSet_singleton y).nullMeasurableSet]
      exact measure_mono (by simpa using hk)
  · refine measure_mono_null (fun y hy => ?_) (ae_iff.mp (ae_norm (E := E)))
    rw [Set.mem_singleton_iff.mp hy]; exact hx

theorem ae_perp (hd : 2 ≤ finrank ℝ E) {x : E} (hx : ‖x‖ = 1) :
    ∀ᵐ z ∂sph E, ‖perp x z‖ = 1 := by
  have h1 (y : E) : ∀ᵐ z ∂sph E, z ≠ y := by
    rw [ae_iff]; simpa using sph_singleton hd y
  filter_upwards [ae_norm, h1 x, h1 (-x)] with z hz hz1 hz2
  have h : z - ⟪x, z⟫ • x ≠ 0 := by
    intro h
    have h2 : z = ⟪x, z⟫ • x := sub_eq_zero.mp h
    have h3 : |⟪x, z⟫| = 1 := by
      have := congrArg norm h2
      rw [norm_smul, hx, hz, mul_one] at this
      exact this.symm
    rcases (abs_eq zero_le_one).mp h3 with h4 | h4
    · rw [h4, one_smul] at h2; exact hz1 h2
    · rw [h4, neg_one_smul] at h2; exact hz2 h2
  rw [perp, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- `perp x z` as a vector of the hyperplane perpendicular to `x`. -/
def perpIn (x z : E) : (ℝ ∙ x)ᗮ :=
  ‖(ℝ ∙ x)ᗮ.orthogonalProjectionOnto z‖⁻¹ • (ℝ ∙ x)ᗮ.orthogonalProjectionOnto z

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem coe_perpIn {x : E} (hx : ‖x‖ = 1) (z : E) : (perpIn x z : E) = perp x z := by
  have h : ((ℝ ∙ x)ᗮ.orthogonalProjectionOnto z : E) = z - ⟪x, z⟫ • x := by
    rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ hx]
  rw [perpIn, perp, Submodule.coe_smul, ← h, Submodule.norm_coe]

omit [Nontrivial E] in
theorem measurable_perpIn (x : E) : Measurable (perpIn x) := by
  have : Measurable (ℝ ∙ x)ᗮ.orthogonalProjectionOnto :=
    ((ℝ ∙ x)ᗮ.orthogonalProjectionOnto).continuous.measurable
  unfold perpIn; fun_prop

/-- The normalized perpendicular component of a uniform vector is uniform. -/
theorem mp_perpIn (hd : 2 ≤ finrank ℝ E) {x : E} (hx : ‖x‖ = 1) [Nontrivial (ℝ ∙ x)ᗮ] :
    MeasurePreserving (perpIn x) (sph E) (sph (ℝ ∙ x)ᗮ) := by
  refine ⟨measurable_perpIn x, ?_⟩
  have h0 : IsProbabilityMeasure ((sph E).map (perpIn x)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_perpIn x).aemeasurable).mpr inferInstance
  refine sph_unique_of_reflection ?_ fun v => ?_
  · rw [ae_map_iff (measurable_perpIn x).aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)]
    filter_upwards [ae_perp hd hx] with z hz
    change ‖(perpIn x z : E)‖ = 1
    rw [coe_perpIn hx, hz]
  · let R := ofIso (Submodule.reflection (ℝ ∙ (v : E))ᗮ)
    rw [Measure.map_map (LinearIsometryEquiv.continuous _).measurable (measurable_perpIn x)]
    conv_rhs => rw [← (mp_sph R).map_eq, Measure.map_map (measurable_perpIn x)
      (measurable_act_right R)]
    congr 1
    funext z
    have hRx : act R x = x := by
      rw [act_ofIso]
      refine Submodule.reflection_mem_subspace_eq_self ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
    have hR (w : (ℝ ∙ x)ᗮ) :
        ((Submodule.reflection (ℝ ∙ v)ᗮ w : (ℝ ∙ x)ᗮ) : E) = act R (w : E) := by
      rw [act_ofIso, Submodule.reflection_orthogonal_apply, Submodule.reflection_orthogonal_apply,
        Submodule.reflection_singleton_apply, Submodule.reflection_singleton_apply]
      simp
    refine Subtype.ext ?_
    simp only [Function.comp_apply]
    rw [hR, coe_perpIn hx, coe_perpIn hx, act_perp, hRx]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem finrank_perp {x : E} (hx : ‖x‖ = 1) : finrank ℝ (ℝ ∙ x)ᗮ + 1 = finrank ℝ E := by
  have h := (ℝ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (by rintro rfl; simp at hx)] at h
  lia

theorem integral_inner_perp (hd : 2 ≤ finrank ℝ E) {x : E} (hx : ‖x‖ = 1) (a : E) (i : ℕ) :
    ∫ z, ⟪a, perp x z⟫ ^ i ∂sph E =
      mom (finrank ℝ E - 1) i * ‖a - ⟪x, a⟫ • x‖ ^ i := by
  have h1 := finrank_perp hx
  have : Nontrivial (ℝ ∙ x)ᗮ := nontrivial_of_finrank_pos (R := ℝ) (by lia)
  let b := (ℝ ∙ x)ᗮ.orthogonalProjectionOnto a
  have hb : (b : E) = a - ⟪x, a⟫ • x := by
    rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ hx]
  have h2 : ∀ z, ⟪a, perp x z⟫ = ⟪b, perpIn x z⟫ := fun z => by
    rw [Submodule.coe_inner, hb, coe_perpIn hx, inner_sub_left, inner_smul_left, inner_perp hx]
    simp
  simp only [h2]
  rw [← hb, Submodule.norm_coe, show finrank ℝ E - 1 = finrank ℝ (ℝ ∙ x)ᗮ by lia,
    ← integral_inner_pow b i]
  have hf : Continuous fun v : (ℝ ∙ x)ᗮ => ⟪b, v⟫ ^ i := by fun_prop
  rw [← (mp_perpIn hd hx).map_eq, integral_map (measurable_perpIn x).aemeasurable
    hf.aestronglyMeasurable]

end BukhZeroSumSphere
