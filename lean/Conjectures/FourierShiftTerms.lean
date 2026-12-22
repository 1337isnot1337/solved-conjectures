import Conjectures.FourierShiftBasic

/-! Merging two blocks gives at least twice their overlapping point
weight times log 2, summed over both directions of a shift. -/

namespace FourierDim.Info.Shift
open Real

variable {a b c x y : ℝ}

private theorem gain_log (pa : 0 < a) (pb : 0 < b) (h : a+b ≤ c) :
    2 * log 2 ≤ (log c-log a) + (log c-log b) := by
  have pc := (add_pos pa pb).trans_le h
  have step : (2:ℝ)^2 * a * b ≤ c^2 := by
    nlinarith only [sq_nonneg (a-b),pow_le_pow_left₀ (add_pos pa pb).le h 2]
  have g := log_le_log (by positivity) step
  rw [log_mul (by positivity) pb.ne',log_mul (by norm_num) pa.ne',log_pow,log_pow] at g
  push_cast at g
  linarith only [g]

private theorem inc (nx : 0 ≤ x) (xa : x ≤ a) (ac : a ≤ c) :
    0 ≤ x * (log c-log a) := by
  rcases nx.eq_or_lt with e|px
  · rw [← e,zero_mul]
  exact mul_nonneg nx (sub_nonneg.mpr (log_le_log (px.trans_le xa) ac))

theorem gain (nx : 0 ≤ x) (ny : 0 ≤ y) (xa : x ≤ a) (yb : y ≤ b) (h : a+b ≤ c) :
    2 * log 2 * min x y ≤
      (x*log c - x*log a) + (y*log c - y*log b) := by
  rw [← mul_sub,← mul_sub]
  have ac := (le_add_of_nonneg_right (ny.trans yb)).trans h
  have bc := (le_add_of_nonneg_left (nx.trans xa)).trans h
  rcases nx.eq_or_lt with ex|px
  · rw [← ex,min_eq_left ny,mul_zero,zero_mul,zero_add]
    exact inc ny yb bc
  rcases ny.eq_or_lt with ey|py
  · rw [← ey,min_eq_right nx,mul_zero,zero_mul,add_zero]
    exact inc nx xa ac
  have g := gain_log (px.trans_le xa) (py.trans_le yb) h
  rw [mul_comm _ (min x y)]
  refine (mul_le_mul_of_nonneg_left g (le_min nx ny)).trans ?_
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (log_le_log (px.trans_le xa) ac)))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr (log_le_log (py.trans_le yb) bc)))

end FourierDim.Info.Shift
