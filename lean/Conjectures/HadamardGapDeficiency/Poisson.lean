import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Cauchy

/-!
# The Poisson kernel of the upper half-plane

The mean value `E_{u+iy} φ` of the written proof is `∫ x, φ (u + y * x) ∂P`, where `P` is the
standard Cauchy distribution. This file computes the exponential integrals of `P`, proves the
semigroup property, and bounds one growth moment.
-/

open MeasureTheory ProbabilityTheory Real Complex Filter Topology
open scoped ENNReal NNReal FourierTransform

namespace HadamardGapDeficiency

/-- The standard Cauchy distribution, i.e. the Poisson kernel of the upper half-plane at `i`. -/
noncomputable def P : Measure ℝ := cauchyMeasure 0 1

instance : IsProbabilityMeasure P := by unfold P; infer_instance

/-- The density of `P`. -/
noncomputable def dens (x : ℝ) : ℝ := π⁻¹ * (x ^ 2 + 1)⁻¹

lemma dens_pos (x : ℝ) : 0 < dens x := by unfold dens; positivity

lemma continuous_dens : Continuous dens := by
  unfold dens
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x => by positivity)

lemma P_eq : P = volume.withDensity fun x => ENNReal.ofReal (dens x) := by
  unfold P
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  congr 1
  ext x
  simp [cauchyPDF_def, cauchyPDFReal_def, dens]

lemma integral_P {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x, g x ∂P = ∫ x, dens x • g x := by
  rw [P_eq, integral_withDensity_eq_integral_toReal_smul
    (by exact (continuous_dens.measurable).ennreal_ofReal) (by simp)]
  simp [ENNReal.toReal_ofReal (dens_pos _).le]

lemma integrable_dens : Integrable dens := by
  have h := integrable_cauchyPDFReal 0 (γ := 1)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [cauchyPDFReal_def, dens]

private lemma fourier_side (v : ℝ) :
    𝓕 (fun x : ℝ => (rexp (-(2 * π * |x|)) : ℂ)) v = (dens v : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hp : (0 : ℝ) < 2 * π := by positivity
  have h1 : ((2 * π : ℝ) * (1 - v * I) : ℂ).re = 2 * π := by simp
  have h2 : (-((2 * π : ℝ) * (1 + v * I)) : ℂ).re = -(2 * π) := by simp
  have hA : ∀ x ∈ Set.Iic (0 : ℝ), cexp ((2 * π : ℝ) * (1 - v * I) * x)
      = cexp (↑(-2 * π * x * v) * I) • (rexp (-(2 * π * |x|)) : ℂ) := by
    intro x hx
    rw [abs_of_nonpos hx, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hB : ∀ x ∈ Set.Ioi (0 : ℝ), cexp (-((2 * π : ℝ) * (1 + v * I)) * x)
      = cexp (↑(-2 * π * x * v) * I) • (rexp (-(2 * π * |x|)) : ℂ) := by
    intro x hx
    rw [abs_of_pos hx, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have iA := (integrableOn_exp_mul_complex_Iic (a := (2 * π : ℝ) * (1 - v * I))
    (by rw [h1]; exact hp) 0).congr_fun hA measurableSet_Iic
  have iB := (integrableOn_exp_mul_complex_Ioi (a := -((2 * π : ℝ) * (1 + v * I)))
    (by rw [h2]; linarith) 0).congr_fun hB measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi iA iB, ← setIntegral_congr_fun measurableSet_Iic hA,
    ← setIntegral_congr_fun measurableSet_Ioi hB,
    integral_exp_mul_complex_Iic (by rw [h1]; exact hp),
    integral_exp_mul_complex_Ioi (by rw [h2]; linarith)]
  have e1 : (1 - v * I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have e2 : (1 + v * I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have e3 : (v ^ 2 + 1 : ℂ) ≠ 0 := by
    have : (v ^ 2 + 1 : ℂ) = (1 - v * I) * (1 + v * I) := by ring_nf; simp
    rw [this]; exact mul_ne_zero e1 e2
  have e4 : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  unfold dens
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  field_simp
  ring_nf
  simp

/-- `∫ e^{iωx} dP = e^{-|ω|}`. -/
lemma integral_exp_P (ω : ℝ) : ∫ x, cexp (ω * x * I) ∂P = (rexp (-|ω|) : ℂ) := by
  have hc : Continuous fun x : ℝ => (rexp (-(2 * π * |x|)) : ℂ) := by fun_prop
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hi : Integrable fun x : ℝ => (rexp (-(2 * π * |x|)) : ℂ) := by
    apply Integrable.ofReal
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_exp_mul_Iic hp 0).congr_fun (fun x hx => ?_) measurableSet_Iic
      simp only [abs_of_nonpos (Set.mem_Iic.1 hx)]; congr 1; ring
    · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hp) 0).congr_fun (fun x hx => ?_)
        measurableSet_Ioi
      simp only [abs_of_pos (Set.mem_Ioi.1 hx)]; congr 1; ring
  have hF : 𝓕 (fun x : ℝ => (rexp (-(2 * π * |x|)) : ℂ)) = fun v => (dens v : ℂ) :=
    funext fourier_side
  have hi2 : Integrable (𝓕 (fun x : ℝ => (rexp (-(2 * π * |x|)) : ℂ))) := by
    rw [hF]; exact integrable_dens.ofReal
  have := congrFun (hc.fourierInv_fourier_eq hi hi2) (ω / (2 * π))
  rw [hF, Real.fourierInv_eq'] at this
  rw [integral_P]
  have e : -(2 * π * |ω / (2 * π)|) = -|ω| := by
    rw [abs_div, abs_of_pos hp]; field_simp
  simp only [e] at this
  rw [← this]
  congr 1
  ext x
  rw [smul_eq_mul, real_smul, mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp

/-- The semigroup property, (1) in the written proof. -/
lemma semigroup {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ ((a + b) * x) ∂P = ∫⁻ x, ∫⁻ y, φ (a * x + b * y) ∂P ∂P := by
  have h : P.map (fun x => (a + b) * x)
      = (P.prod P).map (fun p : ℝ × ℝ => a * p.1 + b * p.2) := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := P)
      (f := fun x => (a + b) * x) (by fun_prop)).2 inferInstance
    have := (Measure.isProbabilityMeasure_map_iff (μ := P.prod P)
      (f := fun p : ℝ × ℝ => a * p.1 + b * p.2) (by fun_prop)).2 inferInstance
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    have e1 : ∀ x : ℝ, cexp (t * ((a + b) * x : ℝ) * I) = cexp ((t * (a + b) : ℝ) * x * I) := by
      intro x; congr 1; push_cast; ring
    have e2 : ∀ p : ℝ × ℝ, cexp (t * (a * p.1 + b * p.2 : ℝ) * I)
        = cexp ((t * a : ℝ) * p.1 * I) * cexp ((t * b : ℝ) * p.2 * I) := by
      intro p; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [e1, e2]
    rw [integral_prod_mul (fun x : ℝ => cexp ((t * a : ℝ) * x * I))
      (fun x : ℝ => cexp ((t * b : ℝ) * x * I)), integral_exp_P, integral_exp_P, integral_exp_P]
    rw [← Complex.ofReal_mul, ← Real.exp_add, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    congr 2; ring
  rw [← lintegral_map hφ (by fun_prop : Measurable fun x : ℝ => (a + b) * x), h,
    lintegral_map hφ (by fun_prop), lintegral_prod _ (by fun_prop)]

/-- The growth moment used in Lemma 1. -/
lemma integrable_growth : Integrable (fun x : ℝ => (1 + |x|) ^ (3 / 4 : ℝ)) P := by
  rw [P_eq, integrable_withDensity_iff_integrable_smul'
    (by exact (continuous_dens.measurable).ennreal_ofReal) (by simp)]
  have h : Integrable fun x : ℝ => (1 + ‖x‖) ^ (-(5 / 4 : ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  refine (h.const_mul (2 * π⁻¹)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have := continuous_dens.measurable
    fun_prop
  · have hx : 0 < 1 + |x| := by positivity
    rw [ENNReal.toReal_ofReal (dens_pos x).le, smul_eq_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (dens_pos x), abs_of_nonneg (by positivity)]
    have e : (1 + |x|) ^ (3 / 4 : ℝ) = (1 + |x|) ^ (-(5 / 4 : ℝ)) * (1 + |x|) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]; norm_num
    rw [e, dens]
    have h1 : (1 + |x|) ^ 2 ≤ 2 * (x ^ 2 + 1) := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have h2 : (x ^ 2 + 1)⁻¹ * (1 + |x|) ^ 2 ≤ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    calc π⁻¹ * (x ^ 2 + 1)⁻¹ * ((1 + |x|) ^ (-(5 / 4 : ℝ)) * (1 + |x|) ^ 2)
        = π⁻¹ * (1 + |x|) ^ (-(5 / 4 : ℝ)) * ((x ^ 2 + 1)⁻¹ * (1 + |x|) ^ 2) := by ring
      _ ≤ π⁻¹ * (1 + |x|) ^ (-(5 / 4 : ℝ)) * 2 := by gcongr
      _ = _ := by ring

end HadamardGapDeficiency
