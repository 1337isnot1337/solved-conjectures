import Conjectures.ABSSNumPower

namespace ABSS.Numeric
open Real Filter
noncomputable section

variable {d B p : ℝ} (h : Large d)
include h

theorem Large.logK : 1 ≤ log (d^(0.0001:ℝ)) := by
  rw [log_rpow h.pos]
  linarith only [h.log_lo]

theorem Large.tiny : d^(-0.125:ℝ)*d^(0.025:ℝ) ≤ 1/100 := by
  rw [← rpow_add h.pos]
  norm_num
  rw [rpow_neg h.pos.le,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h.constant (by norm_num) (by norm_num))

theorem Large.square : (d^(-0.125:ℝ)*d^(0.025:ℝ))^2 ≤ d^(-0.19:ℝ) := by
  rw [← rpow_add h.pos,← rpow_mul_natCast h.pos.le]
  exact h.power (by norm_num)

theorem Large.bound : d^(0.29:ℝ)*d^(-0.65:ℝ)*(d^(0.0001:ℝ))^2 ≤ 1 := by
  rw [← rpow_add h.pos,← rpow_mul_natCast h.pos.le,← rpow_add h.pos]
  exact rpow_le_one_of_one_le_of_nonpos h.d1 (by norm_num)

theorem Large.prob : 2*d^(0.29:ℝ)*d^(-0.65:ℝ)*(d^(0.0001:ℝ))^4 ≤ d^(-0.19:ℝ) := by
  rw [← rpow_mul_natCast h.pos.le,mul_assoc 2,mul_assoc 2,← rpow_add h.pos,← rpow_add h.pos]
  exact h.absorb (by norm_num) (by norm_num)

theorem Large.rej : 32*(d^(-0.125:ℝ))^2*(d^(0.025:ℝ)+1) ≤ d^(-0.19:ℝ) := by
  calc
    _ ≤ 64*((d^(-0.125:ℝ))^2*d^(0.025:ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_left (h.one (a:=0.025) (by norm_num))
        (sq_nonneg (d^(-0.125:ℝ)))]
    _ ≤ _ := by
      rw [← rpow_mul_natCast h.pos.le,← rpow_add h.pos]
      exact h.absorb (by norm_num) (by norm_num)

end
end ABSS.Numeric
