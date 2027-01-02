import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Elementary asymptotic inequalities used in the scale-separation argument

Each statement holds for all sufficiently large real arguments.  Here `x` plays the role
of `b`, `B` of `log b`, and `k`, `d` of the length and right end of the upper interval.
-/

namespace Erdos288HarmonicIntervals

open Filter Asymptotics Real

/-- `x / (17 (log x)^{4/3}) → ∞`. -/
theorem asymp_K_large (M : ℝ) :
    ∀ᶠ x : ℝ in atTop, M ≤ x / (17 * Real.log x ^ (4 / 3 : ℝ)) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 / 3 : ℝ) one_pos).def
    (show (0 : ℝ) < 1 / (17 * (|M| + 1)) by positivity)
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with x hx hxe
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLp : 1 ≤ Real.log x ^ (4 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_one, Real.norm_of_nonneg hx0.le] at hx
  rw [le_div_iff₀ (by positivity)]
  have hM : M ≤ |M| + 1 := by linarith [le_abs_self M]
  have : 17 * Real.log x ^ (4 / 3 : ℝ) * (|M| + 1) ≤ x := by
    have h1 := mul_le_mul_of_nonneg_right hx (show (0 : ℝ) ≤ 17 * (|M| + 1) by positivity)
    have e : 1 / (17 * (|M| + 1)) * x * (17 * (|M| + 1)) = x := by
      field_simp
    rw [e] at h1
    linarith
  nlinarith [abs_nonneg M]

/-- `log (x / (17 (log x)^{4/3})) ≥ (log x) / 2`. -/
theorem asymp_log_K (_u : Unit) :
    ∀ᶠ x : ℝ in atTop, Real.log x / 2 ≤ Real.log (x / (17 * Real.log x ^ (4 / 3 : ℝ))) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 / 3 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).def
    (show (0 : ℝ) < 1 / 17 by norm_num)
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with x hx hxe
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLp : 1 ≤ Real.log x ^ (4 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
  have h17 : 17 * Real.log x ^ (4 / 3 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by linarith
  rw [Real.log_div hx0.ne' (by positivity)]
  have := Real.log_le_log (by positivity) h17
  rw [Real.log_rpow hx0] at this
  linarith

/-- `B^{4/3} ≤ s (B/2)^{3/2} / √(log B)` for large `B`. -/
theorem asymp_sander_range {s : ℝ} (hs : 0 < s) :
    ∀ᶠ B : ℝ in atTop,
      B ^ (4 / 3 : ℝ) ≤ s * (B / 2) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log B) := by
  have h := (isLittleO_log_rpow_rpow_atTop (1 / 2 : ℝ) (show (0 : ℝ) < 1 / 6 by norm_num)).def
    (show (0 : ℝ) < s / 3 by positivity)
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with B hB hBe
  have hB0 : 0 < B := lt_of_lt_of_le (Real.exp_pos 1) hBe
  have hL : 1 ≤ Real.log B := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hBe
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hB
  rw [← Real.sqrt_eq_rpow] at hB
  have hsq : 0 < Real.sqrt (Real.log B) := Real.sqrt_pos.2 (by linarith)
  rw [le_div_iff₀ hsq, Real.div_rpow hB0.le (by norm_num)]
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have h8 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (3 / 2 : ℝ)]
  have h2p : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hsplit : B ^ (3 / 2 : ℝ) = B ^ (4 / 3 : ℝ) * B ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hB0]; norm_num
  rw [hsplit]
  have hb43 : 0 < B ^ (4 / 3 : ℝ) := by positivity
  have hb16 : 0 < B ^ (1 / 6 : ℝ) := by positivity
  rw [mul_div_assoc', le_div_iff₀ h2p]
  have := mul_le_mul_of_nonneg_left hB hb43.le
  nlinarith [mul_pos hb43 hb16, mul_pos hb43 hsq]

/-- `17 B^{4/3} < C exp(t B^{1/3} / 8)` for large `B`. -/
theorem asymp_sander_gain {t C : ℝ} (ht : 0 < t) (hC : 0 < C) :
    ∀ᶠ B : ℝ in atTop, 17 * B ^ (4 / 3 : ℝ) < C * Real.exp (t * B ^ (1 / 3 : ℝ) / 8) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 4 (show 0 < t / 8 by positivity)).def
    (show (0 : ℝ) < C / 18 by positivity)
  have h' := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually h
  filter_upwards [h', eventually_gt_atTop 0] with B hB hB0
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hB
  have hpow : (B ^ (1 / 3 : ℝ)) ^ 4 = B ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; norm_num
  rw [hpow] at hB
  have he : Real.exp (t / 8 * B ^ (1 / 3 : ℝ)) = Real.exp (t * B ^ (1 / 3 : ℝ) / 8) := by
    congr 1; ring
  rw [he] at hB
  have hexp := Real.exp_pos (t * B ^ (1 / 3 : ℝ) / 8)
  nlinarith

/-- `2 B log B + B + log 2 ≤ B^{4/3}` for large `B`. -/
theorem asymp_scale (_u : Unit) :
    ∀ᶠ B : ℝ in atTop, 2 * B * Real.log B + B + Real.log 2 ≤ B ^ (4 / 3 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).def
    (show (0 : ℝ) < 1 / 8 by norm_num)
  have h4 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop 4
  filter_upwards [h, h4, eventually_ge_atTop 1] with B hB hB4 hB1
  have hB0 : 0 < B := by linarith
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB1
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by positivity)] at hB
  have hsplit : B ^ (4 / 3 : ℝ) = B * B ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_one_add' hB0.le (by norm_num)]; norm_num
  rw [hsplit]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  nlinarith

/-- `(2 k^{19/10})^{21/40} < k` for large `k`. -/
theorem asymp_bhp_block (_u : Unit) :
    ∀ᶠ k : ℝ in atTop, (2 * k ^ (19 / 10 : ℝ)) ^ (21 / 40 : ℝ) < k := by
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 400 by norm_num)).eventually_gt_atTop 2
  filter_upwards [h2, eventually_gt_atTop 0] with k hk hk0
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk0.le]
  have hlt : (2 : ℝ) ^ (21 / 40 : ℝ) < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num)
      (show (21 / 40 : ℝ) < 1 by norm_num)
    simpa using this
  have hsplit : k = k ^ (19 / 10 * (21 / 40) : ℝ) * k ^ (1 / 400 : ℝ) := by
    rw [← Real.rpow_add hk0]; norm_num
  have hp : 0 < k ^ (19 / 10 * (21 / 40) : ℝ) := by positivity
  conv_rhs => rw [hsplit]
  rw [mul_comm ((2 : ℝ) ^ (21 / 40 : ℝ))]
  exact mul_lt_mul_of_pos_left (hlt.trans hk) hp

/-- `d^{21/40} ≤ d / 20` for large `d`. -/
theorem asymp_bhp_short (_u : Unit) :
    ∀ᶠ d : ℝ in atTop, d ^ (21 / 40 : ℝ) ≤ d / 20 := by
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 19 / 40 by norm_num)).eventually_ge_atTop 20
  filter_upwards [h2, eventually_gt_atTop 0] with d hd hd0
  have hsplit : d = d ^ (21 / 40 : ℝ) * d ^ (19 / 40 : ℝ) := by
    rw [← Real.rpow_add hd0]; norm_num
  have hp : 0 < d ^ (21 / 40 : ℝ) := by positivity
  rw [le_div_iff₀ (by norm_num)]
  conv_rhs => rw [hsplit]
  nlinarith

end Erdos288HarmonicIntervals
