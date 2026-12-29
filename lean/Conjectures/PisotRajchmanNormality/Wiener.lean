import Conjectures.PisotRajchmanNormality.Reduction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic averages of the Fourier transform

For an atomless probability the averages of `|ft μ|²` tend to zero.
-/

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

namespace PisotRajchmanNormality

/-- The time average of a character. -/
lemma tendsto_average_ex {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun T : ℝ => (T⁻¹ : ℂ) * ∫ t in (0)..T, ex (t * a)) atTop (𝓝 0) := by
  have hc : (2 * Real.pi * a * Complex.I : ℂ) ≠ 0 := by
    simp [ha, Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : ∀ T : ℝ, ∫ t in (0)..T, ex (t * a) = (ex (T * a) - 1) / (2 * Real.pi * a * Complex.I) := by
    intro T
    have h2 : ∀ t : ℝ, ex (t * a) = Complex.exp ((2 * Real.pi * a * Complex.I) * t) := by
      intro t; unfold ex; congr 1; push_cast; ring
    simp only [h2]
    rw [integral_exp_mul_complex hc]
    simp
  refine squeeze_zero_norm' (a := fun T : ℝ => T⁻¹ * (2 / ‖(2 * Real.pi * a * Complex.I : ℂ)‖)) ?_
    (by simpa using tendsto_inv_atTop_zero.mul_const (2 / ‖(2 * Real.pi * a * Complex.I : ℂ)‖))
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [h1, norm_mul, norm_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_ex]; norm_num

/-- **Wiener's average.** -/
theorem tendsto_average_ft_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0)..T, ‖ft μ t‖ ^ 2) atTop (𝓝 0) := by
  have hexm : Measurable ex := continuous_ex.measurable
  -- the square as a double integral
  have h1 : ∀ t : ℝ, ((‖ft μ t‖ ^ 2 : ℝ) : ℂ) = ∫ z : ℝ × ℝ, ex (t * (z.2 - z.1)) ∂(μ.prod μ) := by
    intro t
    have e1 : ∫ z : ℝ × ℝ, ex (t * (z.2 - z.1)) ∂(μ.prod μ)
        = ∫ z : ℝ × ℝ, conj (ex (t * z.1)) * ex (t * z.2) ∂(μ.prod μ) := by
      congr 1; ext z; rw [ex_conj, ← ex_add]; congr 1; ring
    rw [e1, integral_prod_mul (fun x => conj (ex (t * x))) fun y => ex (t * y), integral_conj]
    push_cast
    exact (Complex.conj_mul' _).symm
  have h2 : ∀ T : ℝ, 0 < T → ((T⁻¹ * ∫ t in (0)..T, ‖ft μ t‖ ^ 2 : ℝ) : ℂ)
      = ∫ z : ℝ × ℝ, ((T⁻¹ : ℂ) * ∫ t in (0)..T, ex (t * (z.2 - z.1))) ∂(μ.prod μ) := by
    intro T hT
    push_cast
    rw [integral_const_mul, ← intervalIntegral.integral_ofReal]
    congr 1
    simp only [h1]
    rw [intervalIntegral.integral_of_le hT.le]
    simp only [intervalIntegral.integral_of_le hT.le]
    refine integral_integral_swap (f := fun (t : ℝ) (z : ℝ × ℝ) => ex (t * (z.2 - z.1))) ?_
    exact Integrable.of_bound (hexm.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (norm_ex _).le)
  have h3 : Tendsto (fun T : ℝ => ∫ z : ℝ × ℝ, ((T⁻¹ : ℂ) * ∫ t in (0)..T, ex (t * (z.2 - z.1)))
      ∂(μ.prod μ)) atTop (𝓝 (∫ _ : ℝ × ℝ, (0 : ℂ) ∂(μ.prod μ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      simp only [intervalIntegral.integral_of_le hT.le]
      have : StronglyMeasurable fun z : (ℝ × ℝ) × ℝ => ex (z.2 * (z.1.2 - z.1.1)) :=
        (hexm.comp (by fun_prop)).stronglyMeasurable
      exact (this.integral_prod_right'.const_mul _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with T hT
      refine ae_of_all _ fun z => ?_
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := T)
        (f := fun t => ex (t * (z.2 - z.1))) fun t _ => (norm_ex _).le
      rw [sub_zero, abs_of_pos hT, one_mul] at this
      calc _ ≤ T⁻¹ * T := by gcongr
        _ = 1 := inv_mul_cancel₀ hT.ne'
    · have hdiag : ∀ᵐ z ∂(μ.prod μ), z.2 - z.1 ≠ 0 := by
        have hms : MeasurableSet {z : ℝ × ℝ | z.2 - z.1 ≠ 0} :=
          (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
        rw [Measure.ae_prod_iff_ae_ae hms]
        refine ae_of_all _ fun x => ?_
        filter_upwards [Measure.ae_ne μ x] with y hy
        exact sub_ne_zero.2 hy
      filter_upwards [hdiag] with z hz using tendsto_average_ex hz
  rw [integral_zero] at h3
  have h4 := (Complex.continuous_re.tendsto _).comp (h3.congr' (by
    filter_upwards [eventually_gt_atTop 0] with T hT using (h2 T hT).symm))
  simpa [Function.comp_def] using h4

/-- The logarithmic averages at the end of the second case. -/
lemma tendsto_log_average {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {b : ℝ}
    (hb : 1 < b) {A : ℝ} (hA : 0 < A) {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (fun k : ℕ => ∫ u in (0)..L, ‖ft μ (A * b ^ ((k : ℝ) - u))‖ ^ 2) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hbk : Tendsto (fun k : ℕ => A * b ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop hA
  have h1 := ((tendsto_average_ft_sq (μ := μ)).comp hbk).const_mul (b ^ L / Real.log b)
  rw [mul_zero] at h1
  refine squeeze_zero (fun k => intervalIntegral.integral_nonneg hL fun u _ => by positivity)
    (fun k => ?_) h1
  set T := A * b ^ k with hT
  have hT0 : 0 < T := by positivity
  have hcf : Continuous fun t => ‖ft μ t‖ ^ 2 := (continuous_ft μ).norm.pow 2
  let F : ℝ → ℝ := fun u => T * b ^ (-u)
  have hF : ∀ u, HasDerivAt F (-(Real.log b * F u)) u := fun u => by
    have := ((hasDerivAt_neg u).const_rpow hb0).const_mul T
    refine this.congr_deriv ?_
    simp only [F]; ring
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun u => (hF u).continuousAt
  have e1 : ∀ u, A * b ^ ((k : ℝ) - u) = F u := fun u => by
    simp only [F, hT]
    rw [sub_eq_add_neg, Real.rpow_add hb0, Real.rpow_natCast]; ring
  simp only [e1]
  have e2 : ∫ u in (0)..L, ‖ft μ (F u)‖ ^ 2 * -(Real.log b * F u) = ∫ t in F 0..F L, ‖ft μ t‖ ^ 2 :=
    intervalIntegral.integral_comp_mul_deriv (g := fun t => ‖ft μ t‖ ^ 2) (fun u _ => hF u)
      (by fun_prop) hcf
  have hF0 : F 0 = T := by simp [F]
  have hFpos : ∀ u, 0 < F u := fun u => by simp only [F]; positivity
  have hFL : F L ≤ T := by
    simp only [F]
    have : b ^ (-L) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.le (by linarith)
    nlinarith
  have e3 : ∫ t in F L..T, ‖ft μ t‖ ^ 2 ≤ ∫ t in (0)..T, ‖ft μ t‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (hFpos L).le hFL le_rfl
      (ae_of_all _ fun t => by positivity) (hcf.intervalIntegrable _ _)
  have e4 : ∫ u in (0)..L, ‖ft μ (F u)‖ ^ 2 * (Real.log b * F u) = ∫ t in F L..T, ‖ft μ t‖ ^ 2 := by
    rw [intervalIntegral.integral_symm T, ← hF0, ← e2, ← intervalIntegral.integral_neg]
    congr 1; ext u; ring
  have e5 : ∫ u in (0)..L, ‖ft μ (F u)‖ ^ 2 * (Real.log b * F L)
      ≤ ∫ u in (0)..L, ‖ft μ (F u)‖ ^ 2 * (Real.log b * F u) := by
    have c1 : Continuous fun u => ‖ft μ (F u)‖ ^ 2 := hcf.comp hFc
    refine intervalIntegral.integral_mono_on hL ((c1.mul continuous_const).intervalIntegrable _ _)
      ((c1.mul (continuous_const.mul hFc)).intervalIntegrable _ _) fun u hu => ?_
    have c2 : F L ≤ F u := by
      simp only [F]
      gcongr
      · exact hb.le
      · exact hu.2
    gcongr
  rw [intervalIntegral.integral_mul_const] at e5
  have e6 : F L = T * (b ^ L)⁻¹ := by simp only [F]; rw [Real.rpow_neg hb0.le]
  have hbL : 0 < b ^ L := by positivity
  simp only [Function.comp]
  have e7 := e5.trans (e4.le.trans e3)
  rw [← hT, e6] at *
  rw [show b ^ L / Real.log b * (T⁻¹ * ∫ t in (0)..T, ‖ft μ t‖ ^ 2)
    = (∫ t in (0)..T, ‖ft μ t‖ ^ 2) / (Real.log b * (T * (b ^ L)⁻¹)) by field_simp]
  rwa [le_div_iff₀ (by positivity)]

end PisotRajchmanNormality
