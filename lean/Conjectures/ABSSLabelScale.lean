import Conjectures.ABSSLabelDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Growth estimates for the integral block size and the logarithmic factor. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

open Real Filter

variable {d p b K B : ℝ}

theorem growth : ∀ᶠ d : ℝ in atTop,
    360 ≤ d ∧ 2 ≤ d^(0.005:ℝ) ∧ 10^12*log d ≤ d^(0.0046:ℝ) := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.0046)).const_mul_left
    ((10:ℝ)^12)
  filter_upwards [eventually_ge_atTop (360:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.005)).eventually_ge_atTop 2,
    small.eventuallyLE] with d hd large bound
  have one : 1 ≤ d := by linarith
  refine ⟨hd,large,?_⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ (10:ℝ)^12*log d from mul_nonneg (by positivity) (log_nonneg one)),
    abs_of_nonneg (show 0 ≤ d^(0.0046:ℝ) by positivity)] using bound

theorem size_range (hd : 0 < d) (big : 2 ≤ d^(0.005:ℝ)) :
    let b := (⌊d^(0.005:ℝ)⌋₊:ℝ)
    0 < b ∧ b ≤ d^(0.005:ℝ) ∧ d^(0.005:ℝ) ≤ 2*b := by
  have h := Nat.lt_floor_add_one (d^(0.005:ℝ))
  exact ⟨by linarith,Nat.floor_le (by positivity),by linarith⟩

theorem short_size (hd : 360 ≤ d) (big : d^(1.45:ℝ) ≤ B)
    (lo : d^(-0.01:ℝ)/2 ≤ p) (cap : b ≤ d^(0.005:ℝ)) :
    8*b ≤ p*B := by
  have one : 1 ≤ d := by linarith
  have dp : 0 < d := by linarith
  calc
    _ ≤ 8*d^(0.005:ℝ) := by linarith
    _ ≤ d*d^(0.005:ℝ)/2 := by
      linarith [mul_le_mul_of_nonneg_right (show 16 ≤ d by linarith) (show 0 ≤ d^(0.005:ℝ) by positivity)]
    _ ≤ d^(-0.01:ℝ)/2*d^(1.45:ℝ) := by
      rw [div_mul_eq_mul_div,← rpow_add dp,mul_comm d,← rpow_add_one dp.ne']
      exact div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le one (by norm_num))
        (by norm_num)
    _ ≤ _ := mul_le_mul lo big (by positivity) (by exact le_trans (by positivity) lo)

end
end ABSS.Label
