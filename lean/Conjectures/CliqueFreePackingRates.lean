import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Ring

/-! # Rates for the sparse sampling completion step

Use the same threshold in d for all board sizes up to d^A and all
closed neighborhoods of size at most 1 + d^A.
-/

namespace CliqueFreePacking.Sampling
open Real Filter Asymptotics

private theorem positive_gap : 0 < 3 - exp 1 := by
  have he : exp (1/8) ≤ 1 / (1 - 1/8) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  apply sub_pos.mpr
  calc
    exp 1 = exp (1/8) ^ 8 := by rw [← exp_nat_mul]; norm_num
    _ ≤ (1 / (1 - 1/8)) ^ 8 := pow_le_pow_left₀ (exp_pos _).le he _
    _ < 3 := by norm_num

/-- Six powers of the board size leave an extra factor of d^15. -/
private theorem rectangle_rate {d c : ℝ} (A : ℝ) (hd : 80 ≤ d) (hc : 0 < c) :
    80 * (d ^ A) ^ 6 * exp (-((12*A+30) * log d / c) * c / 2) ≤ 1 := by
  have hd' : 0 < d := by linarith
  have hl := log_nonneg (show 1 ≤ d by linarith)
  have h80 : 80 ≤ exp (15 * log d) := by
    refine hd.trans ?_
    calc
      d = exp (log d) := (exp_log hd').symm
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  calc
    _ ≤ exp (15 * log d) * (d ^ A) ^ 6 * exp (-((12*A+30) * log d / c) * c / 2) := by
      gcongr
    _ = 1 := by
      rw [rpow_def_of_pos hd', ← exp_nat_mul, ← exp_add, ← exp_add,
        neg_mul, div_mul_cancel₀ _ hc.ne']
      convert exp_zero using 2
      ring

private theorem finite_rates {B m s t q : ℝ} (hB : 1 ≤ B) (hm : 0 ≤ m) (hm' : m ≤ B)
    (hs : 0 ≤ s) (hs' : s ≤ 1 + B) (ht : 0 ≤ t) (ht' : t ≤ q)
    (hq : 80 * B ^ 6 * q ≤ 1) :
    m ^ 2 * q ≤ 1 ∧ 4 * (s ^ 2 + 1) * (2*m*t + m*(2*(m^2*q))) ≤ 1 := by
  have hq' := ht.trans ht'
  have hb := zero_le_one.trans hB
  have hpow (n : ℕ) (hn : n ≤ 6) : B^n * q ≤ B^6 * q :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hn) hq'
  have hsq : m ^ 2 * q ≤ B ^ 2 * q := by gcongr
  have hs2 : s ^ 2 + 1 ≤ 5 * B ^ 2 := by
    have hsB : s ≤ 2 * B := by linarith
    nlinarith [pow_le_pow_left₀ hs hsB 2]
  constructor
  · refine hsq.trans ((hpow 2 (by decide)).trans ?_)
    linarith
  calc
    _ ≤ 4 * (5 * B ^ 2) * (2*B*q + B*(2*(B^2*q))) := by gcongr
    _ = 40 * (B^3*q) + 40 * (B^5*q) := by ring
    _ ≤ 1 := by linarith [hpow 3 (by decide), hpow 5 (by decide)]

variable {A c ε : ℝ}

/-- The sampling rate fits the reciprocal cell-weight bound. The geometric
ratio and the numerical local lemma condition hold uniformly over m and s. -/
theorem sampling_rates (hA : 1 ≤ A) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ d : ℝ in atTop,
      let L := (12*A+30) * log d / c
      let D := d ^ ε
      let t := exp (-(3 - exp 1) * c * D / 4)
      let q := exp (-L * c / 2)
      0 ≤ L ∧ L ≤ D ∧
      ∀ m s : ℝ, 0 ≤ m → m ≤ d ^ A → 0 ≤ s → s ≤ 1 + d ^ A →
        m ^ 2 * q ≤ 1 ∧ 4 * (s ^ 2 + 1) * (2*m*t + m*(2*(m^2*q))) ≤ 1 := by
  have hsmall := (isLittleO_log_rpow_atTop he).const_mul_left ((12*A+30) / c)
  filter_upwards [eventually_ge_atTop (80 : ℝ),
    hsmall.def (half_pos positive_gap)] with d hd h
  have hd' : 1 ≤ d := by linarith
  have hD := rpow_nonneg (zero_le_one.trans hd') ε
  have hL : 0 ≤ (12*A+30) * log d / c :=
    div_nonneg (mul_nonneg (by linarith) (log_nonneg hd')) hc.le
  have hrate : (12*A+30) * log d / c ≤ (3 - exp 1) / 2 * d ^ ε := by
    rw [div_mul_eq_mul_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL,
      abs_of_nonneg hD] at h
    exact h
  refine ⟨hL, hrate.trans ?_, fun m s hm hm' hs hs' => ?_⟩
  · exact mul_le_of_le_one_left hD (by linarith [add_one_le_exp 1])
  have ht : exp (-(3 - exp 1) * c * d ^ ε / 4) ≤ exp (-((12*A+30) * log d / c) * c / 2) := by
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hrate hc.le]
  exact finite_rates (one_le_rpow hd' (zero_le_one.trans hA)) hm hm' hs hs'
    (exp_pos _).le ht (rectangle_rate A hd hc)

/-- A uniform upper bound on the weighted conflict sums that is little-o
of 1/log d gives the required mean bound after sampling. -/
theorem sampling_loss (hA : 1 ≤ A) (hc : 0 < c) {loss : ℝ → ℝ}
    (hloss : loss =o[atTop] fun d => 1 / log d) :
    ∀ᶠ d : ℝ in atTop, (12*A+30) * log d / c * loss d ≤ c / 4 := by
  have hsmall := hloss.const_mul_left ((12*A+30) / c)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall.def (show 0 < c/4 by positivity)]
    with d hd h
  have hl := log_pos hd
  have hL : 0 ≤ (12*A+30) / c := div_nonneg (by linarith) hc.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL,
    abs_of_pos (one_div_pos.mpr hl)] at h
  have hb := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self (loss d)) hL).trans h) hl.le
  rw [mul_assoc (c/4), one_div_mul_cancel hl.ne', mul_one] at hb
  convert hb using 1
  ring

end CliqueFreePacking.Sampling
