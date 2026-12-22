import Conjectures.FourierDepthStep

/-! A cubic inequality on the unit interval provides a telescoping
potential for the adaptive depth, with no integral estimates required. -/

namespace FourierDim.Depth
open Real

theorem unit_drop {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1) :
    1-u ≤ 3*(1-u^(0.49975:ℝ)) := by
  have cube : (u^(0.49975:ℝ))^3 ≤ u := by
    rw [← rpow_mul_natCast lo]
    exact rpow_le_self_of_le_one lo hi (by norm_num)
  have rem := mul_nonneg (sq_nonneg (1-u^(0.49975:ℝ)))
    (show 0 ≤ 2+u^(0.49975:ℝ) by positivity)
  linarith

theorem drop_bound {x y : ℝ} (pos : 0 < x) (lo : 0 ≤ y) (hi : y ≤ x) :
    x-y ≤ x^(0.50025:ℝ) * (3*(x^(0.49975:ℝ)-y^(0.49975:ℝ))) := by
  have drop := unit_drop (div_nonneg lo pos.le) ((div_le_one pos).mpr hi)
  rw [div_rpow lo pos.le] at drop
  have split : x^(0.50025:ℝ) * x^(0.49975:ℝ) = x := by
    rw [← rpow_add pos,show (0.50025:ℝ)+0.49975 = 1 by norm_num,rpow_one]
  calc
    x-y = x*(1-y/x) := by rw [mul_sub,mul_one,mul_div_cancel₀ _ pos.ne']
    _ ≤ x*(3*(1-y^(0.49975:ℝ)/x^(0.49975:ℝ))) := mul_le_mul_of_nonneg_left drop pos.le
    _ = x^(0.50025:ℝ)*(3*(x^(0.49975:ℝ)*(1-y^(0.49975:ℝ)/x^(0.49975:ℝ)))) := by
      rw [mul_left_comm x 3,mul_left_comm (x^(0.50025:ℝ)) 3,← mul_assoc (x^(0.50025:ℝ)),split]
    _ = _ := by rw [mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]

theorem price {x y c a : ℝ} (pos : 0 < x) (lo : 0 ≤ y) (hi : y ≤ x) (hc : 3 ≤ c)
    (pay : x^(0.50025:ℝ) * a < x-y) :
    a + c*y^(0.49975:ℝ) ≤ c*x^(0.49975:ℝ) := by
  have le := lt_of_mul_lt_mul_left (pay.trans_le (drop_bound pos lo hi)) (by positivity)
  have gap := sub_nonneg.mpr (rpow_le_rpow lo hi (show (0:ℝ) ≤ 0.49975 by norm_num))
  linarith [mul_le_mul_of_nonneg_right hc gap]

end FourierDim.Depth
