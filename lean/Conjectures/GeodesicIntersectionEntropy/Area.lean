import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Areas of hyperbolic balls

The upper bound is exponential in the radius. Balls have positive area, and the area does not
change under the action of `SL(2, ℝ)`.
-/

open MeasureTheory Set
open scoped MatrixGroups Pointwise UpperHalfPlane ENNReal

namespace GeodesicIntersectionEntropy

/-- Cartesian bound for a region of width `2A√v` at height `v ≥ c`. -/
theorem strip_lintegral_le {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∫⁻ z : ℂ in {z | c ≤ z.im ∧ |z.re| ≤ A * √z.im}, ((1 / ‖z.im‖₊) ^ 2 : NNReal) ≤
      ENNReal.ofReal (4 * A * c ^ (-(1 / 2) : ℝ)) := by
  have hS : MeasurableSet {z : ℂ | c ≤ z.im ∧ |z.re| ≤ A * √z.im} :=
    (measurableSet_le measurable_const Complex.measurable_im).inter
      (measurableSet_le (f := fun z : ℂ => |z.re|) (g := fun z : ℂ => A * √z.im)
        (by fun_prop) (by fun_prop))
  rw [← lintegral_indicator hS,
    ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  refine (lintegral_prod_symm _ ?_).trans_le ?_
  · refine Measurable.aemeasurable ?_
    refine (Measurable.indicator ?_ hS).comp Complex.measurableEquivRealProd.symm.measurable
    fun_prop
  have key : ∀ v : ℝ, (∫⁻ u : ℝ, ({z : ℂ | c ≤ z.im ∧ |z.re| ≤ A * √z.im}.indicator
      (fun z => (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ℝ≥0∞)) (Complex.measurableEquivRealProd.symm (u, v))))
      ≤ (Ioi (c / 1)).indicator (fun v => ENNReal.ofReal (2 * A * v ^ (-(3 / 2) : ℝ))) v +
        ({c} : Set ℝ).indicator (fun _ => ∞) v := by
    intro v
    rcases lt_trichotomy v c with h | h | h
    · refine le_trans (le_of_eq ?_) zero_le
      rw [lintegral_eq_zero_iff']
      · refine Filter.Eventually.of_forall fun u => ?_
        simp [indicator, Complex.measurableEquivRealProd_symm_apply, not_le.2 h]
      · refine Measurable.aemeasurable ?_
        refine (Measurable.indicator ?_ hS).comp ?_ <;> fun_prop
    · simp [h]
    · have hv : 0 < v := hc.trans h
      have e : ∀ u : ℝ, ({z : ℂ | c ≤ z.im ∧ |z.re| ≤ A * √z.im}.indicator
          (fun z => (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ℝ≥0∞))
            (Complex.measurableEquivRealProd.symm (u, v))) =
          (Icc (-(A * √v)) (A * √v)).indicator (fun _ => (((1 / ‖v‖₊) ^ 2 : NNReal) : ℝ≥0∞)) u := by
        intro u
        simp [indicator, Complex.measurableEquivRealProd_symm_apply, h.le, abs_le]
      simp_rw [e]
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
      have e2 : (((1 / ‖v‖₊) ^ 2 : NNReal) : ℝ≥0∞) = ENNReal.ofReal ((1 / v) ^ 2) := by
        rw [ENNReal.ofReal, ENNReal.coe_inj]
        ext; simp [abs_of_pos hv, sq_nonneg]
      rw [e2, ← ENNReal.ofReal_mul (by positivity), div_one, indicator_of_mem (mem_Ioi.2 h)]
      refine le_trans (le_of_eq ?_) le_self_add
      congr 1
      have : v ^ (-(3 / 2) : ℝ) = √v * (1 / v) ^ 2 := by
        have h2 : (1 / v) ^ 2 = v ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hv.le, one_div, inv_pow]; norm_cast
        rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_add hv]; norm_num
      rw [this]; ring
  refine (lintegral_mono key).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator (measurableSet_singleton c)),
    lintegral_indicator (measurableSet_singleton c), lintegral_indicator measurableSet_Ioi]
  simp only [setLIntegral_const, Real.volume_singleton, mul_zero, add_zero, div_one]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    norm_num; ring
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have : 0 < v := hc.trans hv
    positivity

/-- The area of a ball of radius `R` is at most `8 e ^ R`. -/
theorem volume_ball_le (p : ℍ) (R : ℝ) :
    volume (Metric.ball p R) ≤ ENNReal.ofReal (8 * Real.exp R) := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  set T : ℂ → ℂ := fun z => z - p.re
  have hT : MeasurePreserving T := measurePreserving_sub_right volume (p.re : ℂ)
  have hemb : MeasurableEmbedding T := measurableEmbedding_subRight (p.re : ℂ)
  have hy := p.im_pos
  have hsub : UpperHalfPlane.coe '' Metric.ball p R ⊆
      T ⁻¹' {z | p.im * Real.exp (-R) ≤ z.im ∧ |z.re| ≤ √(2 * p.im * Real.exp R) * √z.im} := by
    rintro _ ⟨z, hz, rfl⟩
    have hd : dist z p < R := hz
    have hR : 0 < R := dist_nonneg.trans_lt hd
    have hz0 := z.im_pos
    refine ⟨?_, ?_⟩
    · have := UpperHalfPlane.im_div_exp_dist_le p z
      have h2 : p.im * Real.exp (-R) ≤ p.im / Real.exp (dist p z) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, dist_comm]
        gcongr
      simpa [T] using h2.trans this
    · have h1 := UpperHalfPlane.cosh_dist z p
      have h2 : Real.cosh (dist z p) ≤ Real.exp R := by
        have h5 : Real.exp (-dist z p) ≤ Real.exp R :=
          Real.exp_le_exp.2 (by linarith [dist_nonneg (x := z) (y := p)])
        have h6 := Real.exp_le_exp.2 hd.le
        rw [Real.cosh_eq]; linarith
      have h3 : (z.re - p.re) ^ 2 ≤ dist (z : ℂ) p ^ 2 := by
        rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; nlinarith [mul_self_nonneg (z.im - p.im)]
      have h4 : dist (z : ℂ) p ^ 2 / (2 * z.im * p.im) ≤ Real.exp R := by linarith
      rw [div_le_iff₀ (by positivity)] at h4
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.abs_le_sqrt
      simp only [T, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      nlinarith
  refine (lintegral_mono_set hsub).trans ?_
  have := hT.setLIntegral_comp_preimage_emb hemb
    (fun z : ℂ => (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ℝ≥0∞))
    {z | p.im * Real.exp (-R) ≤ z.im ∧ |z.re| ≤ √(2 * p.im * Real.exp R) * √z.im}
  simp only [T, Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  rw [this]
  refine (strip_lintegral_le (Real.sqrt_nonneg _) (by positivity)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have e : (p.im * Real.exp (-R)) ^ (-(1 / 2) : ℝ) = √(Real.exp R / p.im) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    congr 1
    rw [Real.exp_neg]; field_simp
  rw [e, mul_assoc, ← Real.sqrt_mul (by positivity)]
  have : 2 * p.im * Real.exp R * (Real.exp R / p.im) = 2 * Real.exp R ^ 2 := by field_simp
  rw [this]
  have : √(2 * Real.exp R ^ 2) ≤ 2 * Real.exp R := by
    apply Real.sqrt_le_iff.2
    constructor <;> nlinarith [Real.exp_pos R, sq_nonneg (Real.exp R)]
  linarith

theorem volume_ball_pos (p : ℍ) {δ : ℝ} (hδ : 0 < δ) : 0 < volume (Metric.ball p δ) := by
  rw [UpperHalfPlane.volume_eq_lintegral, setLIntegral_pos_iff (by fun_prop)]
  have hopen : IsOpen (UpperHalfPlane.coe '' Metric.ball p δ) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hs : Function.support (fun z : ℂ => (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ℝ≥0∞)) ∩
      UpperHalfPlane.coe '' Metric.ball p δ = UpperHalfPlane.coe '' Metric.ball p δ := by
    refine inter_eq_right.2 ?_
    rintro _ ⟨z, -, rfl⟩
    have := z.im_pos.ne'
    simp [this]
  rw [hs]
  exact hopen.measure_pos _ ⟨p, p, Metric.mem_ball_self hδ, rfl⟩

theorem volume_smul (g : SL(2, ℝ)) (s : Set ℍ) : volume (g • s) = volume s := by
  have : g • s = (Matrix.SpecialLinearGroup.mapGL ℝ g) • s := rfl
  rw [this, measure_smul]

end GeodesicIntersectionEntropy
