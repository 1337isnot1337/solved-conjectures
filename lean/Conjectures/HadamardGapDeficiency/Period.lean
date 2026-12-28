import Conjectures.HadamardGapDeficiency.Limit

/-!
# Mean values over a period

For an absolutely convergent lacunary sum `g`, this file states Theorem 1 with real integrals and
compares the mean value of `log⁺ |g|` with `log ‖g‖₂`.
-/

open MeasureTheory Real Complex Filter Topology Finset
open scoped ENNReal

namespace HadamardGapDeficiency

/-- The sum `∑ c_k e^{i n_k θ}`. -/
noncomputable def gapSum (c : ℕ → ℂ) (n : ℕ → ℕ) (θ : ℝ) : ℂ := ∑' k, c k * cexp (n k * θ * I)

variable {q : ℝ} {n : ℕ → ℕ} {c : ℕ → ℂ}

lemma continuous_gapSum (hc : Summable fun k => ‖c k‖) (n : ℕ → ℕ) : Continuous (gapSum c n) := by
  have h := continuous_tsum_exp hc n 0
  simp only [zero_add] at h
  exact h

lemma measurable_logInv (s : ℝ) : Measurable (logInv s) := by
  unfold logInv
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (Real.continuous_posLog.measurable.comp (by fun_prop)).ennreal_ofReal

/-- Theorem 1 with real integrals: the zeros form a null set, the integrand is integrable and the
mean value is bounded. -/
lemma mean_bound (hq : 1 < q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ → ℕ) (c : ℕ → ℂ) (A : ℂ), Gap q n →
    (Summable fun k => ‖c k‖) → c ≠ 0 →
    (∀ᵐ θ ∂volume.restrict (Set.Ioc 0 (2 * π)), A + gapSum c n θ ≠ 0) ∧
    IntervalIntegrable (fun θ => log⁺ (√(∑' k, ‖c k‖ ^ 2) * ‖A + gapSum c n θ‖⁻¹)) volume
      0 (2 * π) ∧
    (2 * π)⁻¹ * ∫ θ in 0..2 * π, log⁺ (√(∑' k, ‖c k‖ ^ 2) * ‖A + gapSum c n θ‖⁻¹) ≤ B := by
  obtain ⟨B, hB, h⟩ := limit_bound hq
  refine ⟨B, hB, fun n c A H hc hc0 => ?_⟩
  have hp : 0 < 2 * π := by positivity
  set s := √(∑' k, ‖c k‖ ^ 2)
  have h1 : ∫⁻ θ in Set.Ioc 0 (2 * π), logInv s (A + gapSum c n θ)
      ≤ ENNReal.ofReal (2 * π * B) := h n c A H hc hc0
  have hcont : Continuous fun θ => A + gapSum c n θ :=
    continuous_const.add (continuous_gapSum hc n)
  have hm : Measurable fun θ => logInv s (A + gapSum c n θ) :=
    (measurable_logInv s).comp hcont.measurable
  have hae : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 (2 * π)), A + gapSum c n θ ≠ 0 := by
    filter_upwards [ae_lt_top hm (h1.trans_lt ENNReal.ofReal_lt_top).ne] with θ hθ h0
    rw [h0, logInv, ite_eq_left rfl] at hθ
    exact lt_irrefl _ hθ
  have hmf : Measurable fun θ => log⁺ (s * ‖A + gapSum c n θ‖⁻¹) :=
    Real.continuous_posLog.measurable.comp (by have := hcont.measurable; fun_prop)
  have h2 : ∫⁻ θ in Set.Ioc 0 (2 * π), ENNReal.ofReal (log⁺ (s * ‖A + gapSum c n θ‖⁻¹))
      ≤ ENNReal.ofReal (2 * π * B) := by
    refine le_trans (lintegral_mono fun θ => ?_) h1
    unfold logInv; split_ifs <;> simp
  have hint : Integrable (fun θ => log⁺ (s * ‖A + gapSum c n θ‖⁻¹))
      (volume.restrict (Set.Ioc 0 (2 * π))) := by
    refine ⟨hmf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.posLog_nonneg)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hae, (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).2 hint, ?_⟩
  rw [intervalIntegral.integral_of_le hp.le, inv_mul_le_iff₀ hp]
  rwa [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => Real.posLog_nonneg),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2

lemma norm_gapSum_term (c : ℕ → ℂ) (n : ℕ → ℕ) (k : ℕ) (θ : ℝ) :
    ‖c k * cexp (n k * θ * I)‖ = ‖c k‖ := by
  rw [norm_mul, show (n k * θ * I : ℂ) = ((n k * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The mean square over a period, up to a constant. -/
lemma mean_square (H : Gap q n) (hc : Summable fun k => ‖c k‖) :
    (2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖gapSum c n θ‖ ^ 2 ≤ (1 + c2 q) * ∑' k, ‖c k‖ ^ 2 := by
  have hp : 0 < 2 * π := by positivity
  have := isProb_unif hp
  have hsq := summable_sq hc
  set V := ∑' k, ‖c k‖ ^ 2
  have hV : 0 ≤ V := tsum_nonneg fun _ => by positivity
  have hc2 := H.lac.c2_nonneg
  have hs : ∀ k, ‖c k‖ ≤ √V := fun k =>
    Real.le_sqrt_of_sq_le (hsq.le_tsum k fun _ _ => by positivity)
  have hfin : ∀ N, ∫ t, ‖S c (fun k => (n k : ℝ)) N t‖ ^ 2 ∂unif (2 * π) ≤ (1 + c2 q) * V := by
    intro N
    have h1 := (abs_le.1 (second_moment (decay_unif hp) (by positivity) H.lac
      (Real.sqrt_nonneg V) hs N)).2
    rw [Real.sq_sqrt hV] at h1
    have h2 : ∑ k ∈ range N, ‖c k‖ ^ 2 ≤ V := hsq.sum_le_tsum _ fun _ _ => by positivity
    have h3 : 2 / (2 * π) * V * c2 q ≤ 1 * V * c2 q := by
      gcongr
      rw [div_le_one hp]; linarith [Real.two_le_pi]
    linarith
  have hSe : ∀ N t, S c (fun k => (n k : ℝ)) N t
      = ∑ k ∈ range N, c k * cexp (n k * t * I) := by
    intro N t
    exact sum_congr rfl fun k _ => by rw [ex]; push_cast; rfl
  have hlim : Tendsto (fun N => ∫ t, ‖S c (fun k => (n k : ℝ)) N t‖ ^ 2 ∂unif (2 * π)) atTop
      (𝓝 (∫ t, ‖gapSum c n t‖ ^ 2 ∂unif (2 * π))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (∑' k, ‖c k‖) ^ 2)
      (fun N => Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _)
      (fun N => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hSe]
      gcongr
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_gapSum_term]
      exact hc.sum_le_tsum _ fun _ _ => norm_nonneg _
    · simp only [hSe]
      exact ((summable_exp hc n t).hasSum.tendsto_sum_nat).norm.pow 2
  have hle := le_of_tendsto' hlim hfin
  have hper : Function.Periodic (fun θ => ‖gapSum c n θ‖ ^ 2) (2 * π) := by
    intro θ
    simp only [gapSum]
    congr 3
    ext k
    congr 1
    rw [show (n k * ((θ + 2 * π : ℝ) : ℂ) * I : ℂ) = n k * θ * I + n k * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have e := hper.intervalIntegral_add_eq (-π) 0
  rw [zero_add] at e
  rw [← e, show -π + 2 * π = π by ring]
  refine le_trans (le_of_eq ?_) hle
  rw [unif, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    show 2 * π / 2 = π by ring, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- The mean value of `log⁺ |g|` is at most `½ log (1 + C ‖g‖₂²)`. -/
lemma mean_posLog_le (H : Gap q n) (hc : Summable fun k => ‖c k‖) :
    (2 * π)⁻¹ * ∫ θ in 0..2 * π, log⁺ ‖gapSum c n θ‖
      ≤ 1 / 2 * Real.log (1 + (1 + c2 q) * ∑' k, ‖c k‖ ^ 2) := by
  have hp : 0 < 2 * π := by positivity
  have hsq := mean_square H hc
  have hc2 := H.lac.c2_nonneg
  have hV : 0 ≤ ∑' k, ‖c k‖ ^ 2 := tsum_nonneg fun _ => by positivity
  set D := 1 + (1 + c2 q) * ∑' k, ‖c k‖ ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have hcg := continuous_gapSum hc n
  have hpt : ∀ θ, log⁺ ‖gapSum c n θ‖
      ≤ 1 / 2 * (Real.log D + D⁻¹ - 1) + 1 / 2 * D⁻¹ * ‖gapSum c n θ‖ ^ 2 := by
    intro θ
    set x := ‖gapSum c n θ‖
    have h1 : log⁺ x ≤ 1 / 2 * Real.log (1 + x ^ 2) := by
      rw [Real.posLog_def]
      refine max_le ?_ ?_
      · have := Real.log_nonneg (show 1 ≤ 1 + x ^ 2 by nlinarith [sq_nonneg x])
        exact (by linarith : (0 : ℝ) ≤ 1 / 2 * Real.log (1 + x ^ 2))
      · rcases (norm_nonneg (gapSum c n θ)).eq_or_lt with h | h
        · have := Real.log_nonneg (show 1 ≤ 1 + x ^ 2 by nlinarith [sq_nonneg x])
          have e : Real.log x = 0 := by rw [show x = 0 from h.symm, Real.log_zero]
          linarith
        · have := Real.log_le_log (by positivity : 0 < x ^ 2) (by linarith : x ^ 2 ≤ 1 + x ^ 2)
          rw [Real.log_pow] at this
          push_cast at this; linarith
    have h2 : Real.log (1 + x ^ 2) ≤ Real.log D + ((1 + x ^ 2) * D⁻¹ - 1) := by
      have h3 := Real.log_le_sub_one_of_pos (show 0 < (1 + x ^ 2) * D⁻¹ by positivity)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_inv] at h3
      linarith
    linarith
  have i1 : IntervalIntegrable (fun θ => log⁺ ‖gapSum c n θ‖) volume 0 (2 * π) :=
    (Real.continuous_posLog.comp hcg.norm).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => 1 / 2 * D⁻¹ * ‖gapSum c n θ‖ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => 1 / 2 * D⁻¹ * ‖gapSum c n θ‖ ^ 2).intervalIntegrable _ _
  have h4 := intervalIntegral.integral_mono_on hp.le i1 (intervalIntegrable_const.add i2)
    fun θ _ => hpt θ
  rw [intervalIntegral.integral_add intervalIntegrable_const i2,
    intervalIntegral.integral_const_mul (1 / 2 * D⁻¹) (fun θ => ‖gapSum c n θ‖ ^ 2),
    intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at h4
  have h5 : (2 * π)⁻¹ * ∫ θ in 0..2 * π, log⁺ ‖gapSum c n θ‖
      ≤ 1 / 2 * (Real.log D + D⁻¹ - 1)
        + 1 / 2 * D⁻¹ * ((2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖gapSum c n θ‖ ^ 2) := by
    calc _ ≤ (2 * π)⁻¹ * (2 * π * (1 / 2 * (Real.log D + D⁻¹ - 1))
          + 1 / 2 * D⁻¹ * ∫ θ in 0..2 * π, ‖gapSum c n θ‖ ^ 2) := by gcongr
      _ = _ := by field_simp
  refine h5.trans ?_
  have h6 : 1 / 2 * D⁻¹ * ((2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖gapSum c n θ‖ ^ 2)
      ≤ 1 / 2 * D⁻¹ * (D - 1) := by gcongr; rw [hD]; linarith
  have h7 : 1 / 2 * D⁻¹ * (D - 1) = 1 / 2 * (1 - D⁻¹) := by field_simp
  linarith

end HadamardGapDeficiency
