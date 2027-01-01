import Conjectures.ErdosReddyRational.Growth
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The Mittag-Leffler function

`mittag γ` is the entire function `∑ z ^ j / Γ (γ j + 1)`, called `E γ` in the comments. This file
proves that it is entire, its growth bound, and the Laplace integrals of its terms.
-/

open Complex Set MeasureTheory Filter Metric
open scoped Real Topology FourierTransform

namespace ErdosReddyRational

section MittagLeffler

variable {γ : ℝ}

/-- The Mittag-Leffler function `E γ`. -/
noncomputable def mittag (γ : ℝ) (z : ℂ) : ℂ := ∑' j : ℕ, z ^ j / (Real.Gamma (γ * j + 1) : ℂ)

/-- A Stirling type lower bound. -/
lemma rpow_mul_exp_neg_le_Gamma {x : ℝ} (hx : 0 < x) :
    x ^ x * Real.exp (-x) ≤ Real.Gamma (x + 1) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ x) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (show 0 < x + 1 by linarith)
  have h1 : ∫ t in Ioi x, x ^ x * Real.exp (-t) = x ^ x * Real.exp (-x) := by
    rw [integral_const_mul, integral_exp_neg_Ioi]
  rw [Real.Gamma_eq_integral (by linarith), add_sub_cancel_right, ← h1]
  have hsub : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx.le
  refine le_trans (setIntegral_mono_on ((integrableOn_exp_neg_Ioi x).const_mul _)
    (hint.mono_set hsub) measurableSet_Ioi fun t ht => ?_) (setIntegral_mono_set hint ?_
      hsub.eventuallyLE)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le (le_of_lt ht) hx.le)
      (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _)

lemma Gamma_pos' (hγ : 0 < γ) (j : ℕ) : 0 < Real.Gamma (γ * j + 1) :=
  Real.Gamma_pos_of_pos (by have := mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) j); linarith)

/-- The terms of the series decay geometrically against `exp (3/2 · r ^ (1/γ))`. -/
lemma mittag_term_le (hγ : 0 < γ) {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    r ^ j / Real.Gamma (γ * j + 1)
      ≤ Real.exp (3 / 2 * r ^ γ⁻¹) * ((2 / 3 : ℝ) ^ γ) ^ j := by
  set X := r ^ γ⁻¹ with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg hr _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, div_one, mul_one]
    exact Real.one_le_exp (by positivity)
  set y := γ * j with hy
  have hy0 : 0 < y := mul_pos hγ (Nat.cast_pos.2 hj)
  have hrj : r ^ j = X ^ y := by
    rw [hX, hy, ← Real.rpow_mul hr, inv_mul_cancel_left₀ hγ.ne', Real.rpow_natCast]
  have h23 : ((2 / 3 : ℝ) ^ γ) ^ j = (2 / 3) ^ y := by
    rw [hy, Real.rpow_mul_natCast (by norm_num)]
  have h1 := rpow_mul_exp_neg_le_Gamma hy0
  have key : (3 / 2 * X * Real.exp 1 / y) ^ y ≤ Real.exp (3 / 2 * X) := by
    have h2 : 3 / 2 * X / y ≤ Real.exp (3 / 2 * X / y - 1) := by
      have := Real.add_one_le_exp (3 / 2 * X / y - 1)
      linarith
    have h3 : 3 / 2 * X * Real.exp 1 / y ≤ Real.exp (3 / 2 * X / y) := by
      have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
      rw [← Real.exp_add, sub_add_cancel] at h4
      refine le_trans (le_of_eq ?_) h4
      ring
    refine (Real.rpow_le_rpow (by positivity) h3 hy0.le).trans (le_of_eq ?_)
    rw [← Real.exp_mul, div_mul_cancel₀ _ hy0.ne']
  rw [div_le_iff₀ (Gamma_pos' hγ j), hrj, h23, ← hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by norm_num) _)))
  have e : (3 / 2 * X * Real.exp 1 / y) ^ y * (2 / 3) ^ y * (y ^ y * Real.exp (-y)) = X ^ y := by
    have e1 : Real.exp (-y) = (Real.exp 1 ^ y)⁻¹ := by
      rw [Real.exp_one_rpow, Real.exp_neg]
    rw [Real.div_rpow (by positivity) hy0.le, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by norm_num) hX0, e1]
    have e2 : (3 / 2 : ℝ) ^ y * (2 / 3) ^ y = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have : y ^ y ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have : Real.exp 1 ^ y ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos 1) _).ne'
    field_simp
    linear_combination (X ^ y) * e2
  rw [← e]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key
    (Real.rpow_nonneg (by norm_num) _)) (mul_nonneg (Real.rpow_nonneg hy0.le _)
    (Real.exp_pos _).le)

lemma two_thirds_rpow_lt_one (hγ : 0 < γ) : (2 / 3 : ℝ) ^ γ < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hγ

lemma norm_mittag_term (hγ : 0 < γ) (z : ℂ) (j : ℕ) :
    ‖z ^ j / (Real.Gamma (γ * j + 1) : ℂ)‖ = ‖z‖ ^ j / Real.Gamma (γ * j + 1) := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Gamma_pos' hγ j).le]

lemma summable_mittag (hγ : 0 < γ) (z : ℂ) :
    Summable fun j : ℕ => z ^ j / (Real.Gamma (γ * j + 1) : ℂ) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (two_thirds_rpow_lt_one hγ)).mul_left (Real.exp (3 / 2 * ‖z‖ ^ γ⁻¹))) fun j => ?_
  rw [norm_mittag_term hγ]
  exact mittag_term_le hγ (norm_nonneg _) j

lemma norm_mittag_le (hγ : 0 < γ) (z : ℂ) :
    ‖mittag γ z‖ ≤ Real.exp (3 / 2 * ‖z‖ ^ γ⁻¹) * (1 - (2 / 3) ^ γ)⁻¹ := by
  have hg := (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) γ)
    (two_thirds_rpow_lt_one hγ)).hasSum
  rw [tsum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) γ)
    (two_thirds_rpow_lt_one hγ)] at hg
  refine tsum_of_norm_bounded (hg.mul_left _) fun j => ?_
  rw [norm_mittag_term hγ]
  exact mittag_term_le hγ (norm_nonneg _) j

lemma differentiable_mittag (hγ : 0 < γ) : Differentiable ℂ (mittag γ) := by
  intro z0
  set r := ‖z0‖ + 1 with hr
  have hr0 : 0 ≤ r := by positivity
  have h : DifferentiableOn ℂ (mittag γ) (ball (0 : ℂ) r) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun j => Real.exp (3 / 2 * r ^ γ⁻¹) * ((2 / 3 : ℝ) ^ γ) ^ j)
      ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
        (two_thirds_rpow_lt_one hγ)).mul_left _)
      (fun j => ((differentiable_id.pow j).div_const _).differentiableOn) isOpen_ball
      fun j w hw => ?_
    show ‖w ^ j / _‖ ≤ _
    rw [norm_mittag_term hγ]
    refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ j)
      (Gamma_pos' hγ j).le) (mittag_term_le hγ hr0 j)
    exact (mem_ball_zero_iff.1 hw).le
  refine h.differentiableAt (isOpen_ball.mem_nhds ?_)
  rw [mem_ball_zero_iff, hr]
  linarith

lemma conj_mittag (γ : ℝ) (z : ℂ) : starRingEnd ℂ (mittag γ z) = mittag γ (starRingEnd ℂ z) := by
  rw [mittag, mittag, conj_tsum]
  refine tsum_congr fun j => ?_
  rw [map_div₀, map_pow, conj_ofReal]

/-- The Gamma integral with a complex exponent. -/
lemma integral_rpow_mul_cexp {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (t ^ a : ℝ) * cexp (-s * t)
      = (1 / s) ^ ((a : ℂ) + 1) * Real.Gamma (a + 1) := by
  set F : ℂ → ℂ := fun w => ∫ t in Ioi (0 : ℝ), (t ^ a : ℝ) * cexp (w * t) with hF
  set G : ℂ → ℂ := fun w => (1 / (-w)) ^ ((a : ℂ) + 1) * Real.Gamma (a + 1) with hG
  set U : Set ℂ := {w | w.re < 0} with hU
  have hUo : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hUc : IsPreconnected U := (convex_halfSpace_re_lt 0).isPreconnected
  have hint : ∀ x : ℝ, x < 0 → IntegrableOn (fun t : ℝ => t ^ a * Real.exp (x * t)) (Ioi 0) := by
    intro x hx
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a) (b := -x) (by linarith)
      one_pos (neg_pos.2 hx)
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  have hFd : DifferentiableOn ℂ F U := by
    intro w hw
    set μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity
      (fun t => ((t ^ a).toNNReal : ENNReal)) with hμ
    have hmeas : Measurable fun t : ℝ => (t ^ a).toNNReal :=
      (measurable_id.pow_const a).real_toNNReal
    have hFμ : ∀ v : ℂ, F v = ProbabilityTheory.complexMGF id μ v := by
      intro v
      rw [ProbabilityTheory.complexMGF, hμ, integral_withDensity_eq_integral_smul hmeas]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [NNReal.smul_def, id, Real.coe_toNNReal _ (Real.rpow_nonneg (le_of_lt ht) a),
        real_smul]
    have hset : Iio (0 : ℝ) ⊆ ProbabilityTheory.integrableExpSet id μ := by
      intro x hx
      show Integrable (fun t => Real.exp (x * id t)) μ
      rw [hμ, integrable_withDensity_iff_integrable_smul hmeas]
      refine (hint x hx).congr_fun (fun t ht => ?_) measurableSet_Ioi
      simp only [NNReal.smul_def, id, Real.coe_toNNReal _ (Real.rpow_nonneg (le_of_lt ht) a),
        smul_eq_mul]
    have h1 : w.re ∈ interior (ProbabilityTheory.integrableExpSet id μ) :=
      interior_maximal hset isOpen_Iio hw
    have h2 := (ProbabilityTheory.analyticOnNhd_complexMGF (X := id) (μ := μ) w h1).differentiableAt
    have e : F = ProbabilityTheory.complexMGF id μ := funext hFμ
    rw [e]
    exact h2.differentiableWithinAt
  have hGd : DifferentiableOn ℂ G U := by
    intro w hw
    have hw0 : w ≠ 0 := fun h => by simp [hU, h] at hw
    have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 / (-w)) w :=
      (differentiableAt_const _).div differentiableAt_id.neg (neg_ne_zero.2 hw0)
    refine ((h1.cpow (differentiableAt_const _) (Or.inl ?_)).mul_const _).differentiableWithinAt
    rw [one_div, inv_re]
    exact div_pos (by simpa [hU] using hw) (normSq_pos.2 (neg_ne_zero.2 hw0))
  have hreal : ∀ r : ℝ, 0 < r → F (-r) = G (-r) := by
    intro r hr
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := a + 1) (r := r) (by linarith) hr
    rw [add_sub_cancel_right] at h
    have h1 : F (-r) = ((∫ t in Ioi (0 : ℝ), t ^ a * Real.exp (-(r * t)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      push_cast
      ring_nf
    have h2 : G (-r) = (((1 / r) ^ (a + 1) * Real.Gamma (a + 1) : ℝ) : ℂ) := by
      simp only [hG, neg_neg]
      rw [ofReal_mul, ofReal_cpow (by positivity)]
      push_cast
      rfl
    rw [h1, h2, h]
  have heq : EqOn F G U := by
    refine (hFd.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
      (hGd.analyticOnNhd hUo) hUc (z₀ := -1) (by simp [hU]) ?_
    have htend : Tendsto (fun r : ℝ => (-(r : ℂ))) (𝓝[≠] 1) (𝓝[≠] (-1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous fun r : ℝ => (-(r : ℂ)) := continuous_ofReal.neg
        simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr h
        exact hr (by simpa using congrArg re (show (r : ℂ) = 1 from neg_injective h))
    refine htend.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)] with r hr
    exact hreal r hr
  have h := heq (show -s ∈ U by simpa [hU] using hs)
  simp only [hF, hG, neg_neg] at h
  exact h

end MittagLeffler

end ErdosReddyRational
