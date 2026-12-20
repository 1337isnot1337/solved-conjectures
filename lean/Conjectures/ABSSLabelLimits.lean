import Conjectures.ABSSLabelScale

/-! The label mean and exponential tail use powers with at least 0.0046 of slack. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

open Real Filter

variable {d p b K B : ℝ}

theorem small_product (one : 1 ≤ d) (pp : 0 < p)
    (hi : p ≤ d^(-0.01:ℝ)) (cap : b ≤ d^(0.005:ℝ))
    (growth : 10^12*log d ≤ d^(0.0046:ℝ)) :
    b*p*log d*(d^(0.0001:ℝ))^2 ≤ 1 := by
  have dp : 0 < d := by linarith
  have nn := log_nonneg one
  have small : log d ≤ d^(0.0046:ℝ) := by linarith only [growth,nn]
  calc
    _ ≤ d^(0.005:ℝ)*d^(-0.01:ℝ)*d^(0.0046:ℝ)*(d^(0.0001:ℝ))^2 := by gcongr
    _ ≤ _ := by
      rw [← rpow_mul_natCast dp.le,← rpow_add dp,← rpow_add dp,← rpow_add dp]
      exact rpow_le_one_of_one_le_of_nonpos one (by norm_num)

theorem threshold (one : 1 ≤ d)
    (large : d^(0.005:ℝ) ≤ 2*b) (growth : 10^12*log d ≤ d^(0.0046:ℝ)) :
    27*log d ≤ b/(10000000*1600*(d^(0.0001:ℝ))^4) := by
  have dp : 0 < d := by linarith
  have kp : 0 < (d^(0.0001:ℝ))^4 := by positivity
  have eq : d^(0.0046:ℝ)*(d^(0.0001:ℝ))^4 = d^(0.005:ℝ) := by
    rw [← rpow_mul_natCast dp.le,← rpow_add dp]
    norm_num
  have lb := mul_le_mul_of_nonneg_right growth kp.le
  rw [eq] at lb
  rw [le_div_iff₀ (by positivity)]
  linarith only [lb,large,mul_nonneg (log_nonneg one) kp.le]

end
end ABSS.Label
