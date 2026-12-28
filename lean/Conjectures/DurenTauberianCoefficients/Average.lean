import Conjectures.DurenTauberianCoefficients.Series
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A Taylor coefficient as an average over a thin ring

The coefficient of degree `n-1` of a function analytic in the disc is at most a constant times `n`
times the integral of the modulus over the ring `1 - 2/n < |z| < 1 - 1/n`.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- The ring `1 - 2/n < |z| < 1 - 1/n`. -/
def thinRing (n : ℕ) : Set ℂ := {z | 1 - 2 / (n : ℝ) < ‖z‖ ∧ ‖z‖ < 1 - 1 / (n : ℝ)}

theorem isOpen_thinRing (n : ℕ) : IsOpen (thinRing n) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

variable {h : ℂ → ℂ}

private theorem coef_circle (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (m : ℕ) : ENNReal.ofReal (2 * Real.pi * (‖coef h m‖ * r ^ m)) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖h (r * Complex.exp (θ * Complex.I))‖ₑ := by
  have hpi := Real.pi_pos
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball h1
  have hd : DiffContOnCl ℂ h (ball 0 r) := (hh.mono hsub).diffContOnCl_ball le_rfl
  have hp := hd.hasFPowerSeriesOnBall (R := ⟨r, h0.le⟩) (by exact_mod_cast h0)
  have ha : HasFPowerSeriesAt h (cauchyPowerSeries h 0 r) 0 := hp.hasFPowerSeriesAt
  have he := (ser_coef hh).hasFPowerSeriesOnBall.hasFPowerSeriesAt.eq_formalMultilinearSeries ha
  have h2 : ‖coef h m‖ = ‖cauchyPowerSeries h 0 r m‖ := by
    rw [← he, FormalMultilinearSeries.ofScalars_norm]
  have h3 := norm_cauchyPowerSeries_le h 0 r m
  rw [← h2, abs_of_pos h0, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h0 m)] at h3
  let F : ℝ → ℝ := fun θ => ‖h (r * Complex.exp (θ * Complex.I))‖
  have hFc : Continuous F := by
    refine continuous_norm.comp (hh.continuousOn.comp_continuous (by fun_prop) fun θ => ?_)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
    exact h1
  have hint : IntegrableOn F (Ioo (-Real.pi) Real.pi) :=
    (hFc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hF : ∀ θ : ℝ, ‖h (r * Complex.exp (θ * Complex.I))‖ₑ = ENNReal.ofReal (F θ) := fun θ =>
    (ofReal_norm _).symm
  simp only [hF]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun θ => norm_nonneg _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hper : Function.Periodic F (2 * Real.pi) := by
    intro θ
    simp only [F]
    congr 3
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h4 := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h4
  rw [h4]
  simp only [circleMap, zero_add] at h3
  calc _ ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖h (r * Complex.exp (θ * Complex.I))‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private theorem pow_lower {n : ℕ} (hn : 4 ≤ n) {r : ℝ} (hr : 1 - 2 / (n : ℝ) < r) (h1 : r < 1) :
    Real.exp (-4) ≤ r ^ (n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set x := 2 / (n : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ hn0]; linarith
  have h2 : Real.exp (-(2 * x)) ≤ 1 - x := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ (Real.add_one_le_exp (2 * x))
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h3 : Real.exp (-4) = Real.exp (-(2 * x)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hx]; field_simp; norm_num
  have hr0 : 0 ≤ r := by linarith
  rw [h3]
  calc _ ≤ r ^ n := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) n
    _ ≤ r ^ (n - 1) := pow_le_pow_of_le_one hr0 h1.le (Nat.sub_le _ _)

/-- A coefficient is bounded by the integral over the thin ring. -/
theorem coef_le_ring (hh : DifferentiableOn ℂ h (ball 0 1)) {n : ℕ} (hn : 4 ≤ n) :
    ENNReal.ofReal (‖coef h (n - 1)‖ * (Real.exp (-4) / n)) ≤ ∫⁻ z in thinRing n, ‖h z‖ₑ := by
  have hpi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 2 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have hx2 : 0 < 1 / (n : ℝ) := by positivity
  have hsub : thinRing n ⊆ ball 0 1 := fun z hz => by
    rw [mem_ball_zero_iff]; linarith [hz.2]
  have hm : MeasurableSet (thinRing n) := (isOpen_thinRing n).measurableSet
  have hmeas : Measurable ((thinRing n).indicator fun z => ‖h z‖ₑ) := by
    classical
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (hh.continuousOn.mono hsub).enorm
      continuousOn_const hm
  rw [← lintegral_indicator hm, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      (thinRing n).indicator (fun z => ‖h z‖ₑ) (Complex.polarCoord.symm p) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul (hmeas.comp ?_)
    have : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
      funext Complex.polarCoord_symm_apply
    rw [this]
    fun_prop
  rw [lintegral_prod _ hmeas2.aemeasurable]
  have hsubI : Ioo (1 - 2 / (n : ℝ)) (1 - 1 / n) ⊆ Ioi 0 := fun r hr => by
    have := hr.1
    show 0 < r
    linarith
  refine le_trans ?_ (lintegral_mono_set hsubI)
  calc ENNReal.ofReal (‖coef h (n - 1)‖ * (Real.exp (-4) / n))
      = ∫⁻ _ in Ioo (1 - 2 / (n : ℝ)) (1 - 1 / n),
        ENNReal.ofReal (‖coef h (n - 1)‖ * Real.exp (-4)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        have hr0 : 1 / 2 ≤ r := by linarith [hr.1]
        have hr1 : r < 1 := by linarith [hr.2]
        have hrp : 0 < r := by linarith
        have hsymm (θ : ℝ) : Complex.polarCoord.symm (r, θ) = r * Complex.exp (θ * Complex.I) := by
          rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
          push_cast
          rfl
        have hmem (θ : ℝ) : Complex.polarCoord.symm (r, θ) ∈ thinRing n := by
          have : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hrp]
          rw [thinRing, mem_ofPred_eq, this]
          exact ⟨hr.1, hr.2⟩
        have hin (θ : ℝ) : (thinRing n).indicator (fun z => ‖h z‖ₑ)
            (Complex.polarCoord.symm (r, θ)) = ‖h (r * Complex.exp (θ * Complex.I))‖ₑ := by
          rw [indicator_of_mem (hmem θ), hsymm]
        simp only [hin, smul_eq_mul]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine le_trans ?_ (mul_le_mul_right (coef_circle hh hrp hr1 (n - 1)) _)
        rw [← ENNReal.ofReal_mul hrp.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 := pow_lower hn hr.1 hr1
        have h6 : ‖coef h (n - 1)‖ * Real.exp (-4) ≤ ‖coef h (n - 1)‖ * r ^ (n - 1) :=
          mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
        have h7 : 0 ≤ ‖coef h (n - 1)‖ * r ^ (n - 1) := by positivity
        have h8 : 1 ≤ r * (2 * Real.pi) := by nlinarith [Real.two_le_pi]
        calc _ ≤ 1 * (‖coef h (n - 1)‖ * r ^ (n - 1)) := by linarith
          _ ≤ r * (2 * Real.pi) * (‖coef h (n - 1)‖ * r ^ (n - 1)) :=
              mul_le_mul_of_nonneg_right h8 h7
          _ = _ := by ring

end
end DurenTauberianCoefficients
