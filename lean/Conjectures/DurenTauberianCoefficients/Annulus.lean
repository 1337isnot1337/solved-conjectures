import Conjectures.DurenTauberianCoefficients.Series
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Square integrals of power series over annuli

Parseval's inequality on circles, and its integrated form in polar coordinates.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

private theorem lintegral_poly (p : Polynomial ℂ) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖p.eval (Complex.exp (θ * Complex.I))‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi * ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2) := by
  have hpi := Real.pi_pos
  let F : ℝ → ℝ := fun θ => ‖p.eval (Complex.exp (θ * Complex.I))‖ ^ 2
  have hFc : Continuous F := by fun_prop
  have hF : ∀ θ : ℝ, ‖p.eval (Complex.exp (θ * Complex.I))‖ₑ ^ 2 = ENNReal.ofReal (F θ) := by
    intro θ
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [hF]
  have hint : IntegrableOn F (Ioo (-Real.pi) Real.pi) :=
    (hFc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun θ => sq_nonneg _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  congr 1
  have hper : Function.Periodic F (2 * Real.pi) := by
    intro θ
    simp only [F]
    congr 3
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h1
  rw [h1, p.sum_sq_norm_coeff_eq_circleAverage, Real.circleAverage]
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, smul_eq_mul, F]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

variable {c : ℕ → ℂ} {F : ℂ → ℂ}

/-- Parseval's inequality on the circle of radius `r < 1`. -/
theorem lintegral_circle_le (hF : Ser c F) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ‖F (r * Complex.exp (θ * Complex.I))‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) * ∑' n, ‖c n‖ₑ ^ 2 * ENNReal.ofReal r ^ (2 * n) := by
  let P : ℕ → Polynomial ℂ := fun N =>
    ∑ n ∈ Finset.range N, Polynomial.C (c n * r ^ n) * Polynomial.X ^ n
  have hcoeff (N n : ℕ) : (P N).coeff n = if n < N then c n * r ^ n else 0 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  have heval (N : ℕ) (u : ℂ) : (P N).eval u = ∑ n ∈ Finset.range N, c n * (r * u) ^ n := by
    simp only [P, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [mul_pow, mul_assoc]
  have hlim (θ : ℝ) : Tendsto (fun N => ‖(P N).eval (Complex.exp (θ * Complex.I))‖ₑ ^ 2) atTop
      (𝓝 (‖F (r * Complex.exp (θ * Complex.I))‖ₑ ^ 2)) := by
    simp only [heval]
    have hm : (r : ℂ) * Complex.exp (θ * Complex.I) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h0]
      exact h1
    exact ((ENNReal.continuous_pow 2).tendsto _).comp
      ((hF _ hm).tendsto_sum_nat.enorm)
  calc _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        liminf (fun N => ‖(P N).eval (Complex.exp (θ * Complex.I))‖ₑ ^ 2) atTop := by
        refine lintegral_congr fun θ => ((hlim θ).liminf_eq).symm
    _ ≤ liminf (fun N => ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ‖(P N).eval (Complex.exp (θ * Complex.I))‖ₑ ^ 2) atTop := by
        refine lintegral_liminf_le fun N => ?_
        have : Continuous fun θ : ℝ => (P N).eval (Complex.exp (θ * Complex.I)) := by fun_prop
        exact (ENNReal.continuous_pow 2).measurable.comp this.enorm.measurable
    _ ≤ _ := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨N, hN⟩ := hb.exists
        refine hN.trans ?_
        rw [lintegral_poly, ENNReal.ofReal_mul (by positivity)]
        gcongr
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        refine le_trans (Finset.sum_le_sum fun n _ => ?_) (ENNReal.sum_le_tsum (P N).support)
        rw [hcoeff]
        split_ifs
        · rw [norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg h0, ← pow_mul, mul_comm n 2, ENNReal.ofReal_pow h0]
        · simp

/-- The annulus `u ≤ |z| < 1`. -/
def annulus (u : ℝ) : Set ℂ := {z | u ≤ ‖z‖ ∧ ‖z‖ < 1}

theorem measurableSet_annulus (u : ℝ) : MeasurableSet (annulus u) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem lintegral_annulus_le (hF : Ser c F) (u : ℝ) :
    ∫⁻ z in annulus u, ‖F z‖ₑ ^ 2 ≤ ∫⁻ r in Icc u 1, ENNReal.ofReal r *
      (ENNReal.ofReal (2 * Real.pi) * ∑' n, ‖c n‖ₑ ^ 2 * ENNReal.ofReal r ^ (2 * n)) := by
  rw [← lintegral_indicator (measurableSet_annulus u), ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (lintegral_prod_le _).trans ?_
  rw [← lintegral_indicator measurableSet_Icc]
  refine (setLIntegral_mono_ae' measurableSet_Ioi (g := (Icc u 1).indicator fun r : ℝ =>
    ENNReal.ofReal r * (ENNReal.ofReal (2 * Real.pi) *
      ∑' n, ‖c n‖ₑ ^ 2 * ENNReal.ofReal r ^ (2 * n))) ?_).trans
    (setLIntegral_le_lintegral _ _)
  refine Eventually.of_forall fun r hr => ?_
  have hr0 : 0 < r := hr
  have hn (θ : ℝ) : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
  have hsymm (θ : ℝ) : Complex.polarCoord.symm (r, θ) = r * Complex.exp (θ * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    push_cast
    rfl
  by_cases h : u ≤ r ∧ r < 1
  · rw [indicator_of_mem (show r ∈ Icc u 1 from ⟨h.1, h.2.le⟩)]
    simp only [smul_eq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    refine le_trans (lintegral_mono fun θ => ?_) (lintegral_circle_le hF hr0.le h.2)
    rw [indicator_of_mem (show Complex.polarCoord.symm (r, θ) ∈ annulus u by
      simpa only [annulus, mem_ofPred_eq, hn] using h), hsymm]
  · have : ∀ θ : ℝ, (annulus u).indicator (fun z => ‖F z‖ₑ ^ 2) (Complex.polarCoord.symm (r, θ)) =
        0 := fun θ => indicator_of_notMem (by simpa only [annulus, mem_ofPred_eq, hn] using h) _
    simp only [this, smul_zero, lintegral_zero]
    exact zero_le

private theorem ofReal_sum_enorm {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {B : ℝ}
    (h : ∀ N : ℕ, ∑ n ∈ Finset.range N, b n * ‖c n‖ ^ 2 ≤ B) :
    ∑' n, ENNReal.ofReal (b n) * ‖c n‖ₑ ^ 2 ≤ ENNReal.ofReal B := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (h N))
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (hb n) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ENNReal.ofReal_mul (hb n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The square integral over a thin annulus of a function with square summable coefficients. -/
theorem lintegral_annulus_sq_le (hF : Ser c F) {B : ℝ}
    (hB : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 ≤ B) (u : ℝ) :
    ∫⁻ z in annulus u, ‖F z‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * Real.pi * B * (1 - u)) := by
  have hB0 : 0 ≤ B := by simpa using hB 0
  have hS := ofReal_sum_enorm (c := c) (b := fun _ => 1) (fun _ => zero_le_one) (B := B)
    (by simpa using hB)
  simp only [ENNReal.ofReal_one, one_mul] at hS
  refine (lintegral_annulus_le hF u).trans ?_
  calc _ ≤ ∫⁻ _ in Icc u 1, ENNReal.ofReal (2 * Real.pi * B) := by
        refine setLIntegral_mono measurable_const fun r hr => ?_
        have hr1 : ENNReal.ofReal r ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.2
        rw [ENNReal.ofReal_mul (p := 2 * Real.pi) (by positivity)]
        refine (mul_le_of_le_one_left' hr1).trans ?_
        gcongr
        refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) hS
        exact mul_le_of_le_one_right' (pow_le_one₀ zero_le hr1)
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]

/-- The square integral of the derivative over the disc is at most `π` times the energy bound. -/
theorem lintegral_deriv_sq_le {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {E : ℝ}
    (hE : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 ≤ E) :
    ∫⁻ z in annulus 0, ‖deriv g z‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.pi * E) := by
  have hpi := Real.pi_pos
  refine (lintegral_annulus_le (ser_coef (deriv_differentiableOn hg)) 0).trans ?_
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, ENNReal.ofReal r * (ENNReal.ofReal (2 * Real.pi) *
      ∑' n, ‖coef (deriv g) n‖ₑ ^ 2 * ENNReal.ofReal r ^ (2 * n)) =
      ∑' n, ENNReal.ofReal (2 * Real.pi) * ‖coef (deriv g) n‖ₑ ^ 2 *
        ENNReal.ofReal (r ^ (2 * n + 1)) := by
    intro r hr
    rw [mul_left_comm, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_pow hr.1, pow_succ]
    ring
  rw [setLIntegral_congr_fun measurableSet_Icc h1, lintegral_tsum fun n => by fun_prop]
  have h2 (n : ℕ) : ∫⁻ r in Icc (0 : ℝ) 1, ENNReal.ofReal (2 * Real.pi) *
      ‖coef (deriv g) n‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * n + 1)) =
      ENNReal.ofReal Real.pi * (ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * ‖coef g (n + 1)‖ₑ ^ 2) := by
    rw [lintegral_const_mul _ (by fun_prop)]
    have hI : ∫⁻ r in Icc (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * n + 1)) =
        ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          integral_pow]
        congr 1
        push_cast
        rw [one_pow, zero_pow (by omega)]
        field_simp
        ring
      · exact (by fun_prop : Continuous fun r : ℝ => r ^ (2 * n + 1)).integrableOn_Icc
      · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
        exact pow_nonneg hr.1 _
    rw [hI, coef_deriv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  simp only [h2]
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hpi.le]
  gcongr
  refine le_trans ?_ (ofReal_sum_enorm (c := coef g) (b := fun n => (n : ℝ))
    (fun n => Nat.cast_nonneg n) hE)
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
    (fun n : ℕ => ENNReal.ofReal (n : ℝ) * ‖coef g n‖ₑ ^ 2)

end
end DurenTauberianCoefficients
