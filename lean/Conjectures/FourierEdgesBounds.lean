import Conjectures.FourierEdgesPrune

/-! Scalar estimates for normalized edge counts. -/

namespace FourierDim.Edges
open Real

variable {s a b : ℝ}

theorem label_ratio (pos : 0 < s) (upper : a ≤ s^(0.494:ℝ))
    (lower : 0.000025*s ≤ b) : a/b ≤ 40000*s^(-0.506:ℝ) := by
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) lower)).mpr
  apply upper.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (show 0 ≤ 40000*s^(-0.506:ℝ) by positivity))
  rw [mul_mul_mul_comm,← rpow_add_one pos.ne']
  norm_num

theorem vertex_ratio (pos : 0 < s) (upper : a ≤ s^(1.00425:ℝ))
    (lower : 0.00005*s^2 ≤ b) : a/b ≤ 20000*s^(-0.99575:ℝ) := by
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) lower)).mpr
  apply upper.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (show 0 ≤ 20000*s^(-0.99575:ℝ) by positivity))
  rw [mul_mul_mul_comm,← rpow_natCast s 2,← rpow_add pos]
  norm_num

theorem dest_ratio (pos : 0 < s) (large : 250000 ≤ s^(0.49975:ℝ))
    (upper : a ≤ 2*s^(0.50025:ℝ)) (lower : 0.000025*s ≤ b) : a/b ≤ 8/25 := by
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) lower)).mpr
  have pay := mul_le_mul_of_nonneg_right large (show 0 ≤ s^(0.50025:ℝ) by positivity)
  rw [← rpow_add pos,show (0.49975:ℝ)+0.50025=1 by norm_num,rpow_one] at pay
  linarith

end FourierDim.Edges
