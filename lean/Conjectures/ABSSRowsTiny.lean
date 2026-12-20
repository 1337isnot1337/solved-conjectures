import Conjectures.ABSSRowsArithmetic
import Conjectures.ABSSLabelScale

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section



open Real Filter

theorem tiny_price {b d : ℝ} (hd : 1 ≤ d) (lo : d^(0.005:ℝ) ≤ 2*b)
    (cheap : 10^12*log d ≤ d^(0.0046:ℝ)) :
    tiny b (d^(0.0001:ℝ)) ≤ ((d^(0.02:ℝ))^1000)⁻¹ := by
  have dp : 0 < d := by linarith
  have mult : d^(0.0046:ℝ)*(d^(0.0001:ℝ))^4 ≤ 2*b := by
    rw [← rpow_mul_natCast dp.le,← rpow_add dp]
    norm_num at lo ⊢
    exact lo
  have log : 0 ≤ log d := log_nonneg hd
  have h := (mul_le_mul_of_nonneg_right cheap
    (show 0 ≤ (d^(0.0001:ℝ))^4 by positivity)).trans mult
  rw [tiny,← exp_log (show 0 < (d^(0.02:ℝ))^1000 by positivity),← exp_neg,
    log_pow,log_rpow dp,exp_le_exp,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  norm_num
  linarith only [h, mul_nonneg log (show 0 ≤ (d^(0.0001:ℝ))^4 by positivity)]

theorem width_bounds {B d p : ℝ} (hd : 1 ≤ d) (large : 1024 ≤ d^(0.02:ℝ))
    (low : d^(1.45:ℝ) ≤ B) (high : B ≤ d^6) (lo : d^(-0.01:ℝ)/2 ≤ p) :
    (d^(0.02:ℝ))^71 ≤ p*B/2 ∧ 2*B ≤ (d^(0.02:ℝ))^301 := by
  have dp : 0 < d := by linarith
  have bp : 0 < B := lt_of_lt_of_le (by positivity) low
  have pp : 0 < p := lt_of_lt_of_le (by positivity) lo
  constructor
  · calc
      _ ≤ d^(0.02:ℝ)*(d^(0.02:ℝ))^71/4 := by
        linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ d^(0.02:ℝ) by linarith)
          (show 0 ≤ (d^(0.02:ℝ))^71 by positivity)]
      _ = d^(-0.01:ℝ)/2*d^(1.45:ℝ)/2 := by
        rw [← rpow_mul_natCast dp.le,← rpow_add dp,div_mul_eq_mul_div,← rpow_add dp]
        norm_num
        ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ d^(0.02:ℝ)*d^6 := by gcongr; linarith only [large]
    _ = _ := by
      rw [← rpow_mul_natCast dp.le,← rpow_natCast,← rpow_add dp]
      norm_num
end
end ABSS.Rows
