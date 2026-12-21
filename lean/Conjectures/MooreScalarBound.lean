import Conjectures.MooreScalarChoice
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Splitting according to the normalized polynomial avoids selecting
a root of the walk polynomial when estimating the logarithm. -/

namespace MooreGap.Scalar
open Filter Real Roots

variable {m : ℕ} {z x w : ℝ}

theorem away (hm : m = 3 ∨ m = 5) (hz : 1 ≤ z) (room : log 4 ≤ log z/50)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : 0 < |x|) (small : |R z m x| ≤ 1/100) :
    log |x| + 3/4 * (R z m x * w) * log z ≤ 52/100 * log z := by
  have zp := zero_lt_one.trans_le hz
  have lp := log_nonneg hz
  have up := location hm zp small
  rw [← sq_abs] at up
  have t := log_le_log (pow_pos hx 2) up
  rw [log_pow,log_mul (by norm_num) zp.ne'] at t
  have l := weighted hw hw' (by norm_num) ((le_abs_self _).trans small)
  norm_num only [Nat.cast_ofNat] at t
  linarith only [room,t,mul_le_mul_of_nonneg_right l lp,lp]

theorem close (hm : m = 3 ∨ m = 5) (hz : 1 ≤ z) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hx : 0 < |x|) (tiny : |x| * z^(m/2) ≤ z^(1/100:ℝ)) :
    log |x| + 3/4 * (R z m x * w) * log z ≤ 52/100 * log z := by
  have zp := zero_lt_one.trans_le hz
  have lp := log_nonneg hz
  have t := log_le_log (mul_pos hx (pow_pos zp (m/2))) tiny
  rw [log_mul hx.ne' (by positivity),log_pow,log_rpow zp] at t
  have low : (1:ℝ) ≤ ((m/2:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ m/2)
  have one : |x| ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (pow_pos zp (m/2))).mp
    rw [one_mul]
    exact tiny.trans (by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hz (by linarith))
  have top : x^2 ≤ z := by
    rw [← sq_abs]
    exact (pow_le_one₀ hx.le one).trans hz
  have l := weighted hw hw' (by positivity) (near_zero hm zp top)
  linarith only [t,mul_le_mul_of_nonneg_right l lp,mul_le_mul_of_nonneg_right low lp,lp]

theorem bound {m : ℕ} (hm : m = 3 ∨ m = 5) :
    ∀ᶠ z : ℝ in atTop, ∀ x w : ℝ, 0 ≤ w → w ≤ 1 →
      |P z m x| ≤ (log z)^(1/8:ℝ) → P z m x ≠ 0 →
        log |x| + 3/4 * (R z m x * w) * log z ≤ 52/100 * log z := by
  have lim := (isLittleO_log_rpow_rpow_atTop (1/8) (by norm_num : (0:ℝ) < 1/100)).def
    (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually_ge_atTop (50*log 4),
    lim] with z hz room dom
  intro x w hw hw' le ne
  have zp := zero_lt_one.trans_le hz
  have xp : 0 < |x| := by
    apply abs_pos.mpr
    intro h
    exact ne (by rw [relate hm zp,h,zero_mul,zero_mul])
  rcases le_total |R z m x| (1/100) with small|large
  · exact away hm hz (by linarith) hw hw' xp small
  apply close hm hz hw hw' xp
  rw [magnitude hm zp] at le
  have lp := log_nonneg hz
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (log z)^(1/8:ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ z^(1/100:ℝ) by positivity)] at dom
  linarith only [mul_le_mul_of_nonneg_left large (show 0 ≤ |x| * z^(m/2) by positivity),
    le,dom]

end MooreGap.Scalar
