import Conjectures.ABSSLabelLimits

/-! The simultaneous failure estimate absorbs a polynomial of degree 26 in the guest degree. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

open Real Filter

variable {d p b K B : ℝ}

theorem numeric_bound (hd : 360 ≤ d) (hb : 1 ≤ B)
    (hi : B ≤ d^6) (growth : 27*log d ≤ b/(10000000*1600*K^4)) :
    4*(2*B*d+1)^2*(2*B)*(4*B+1)*risk b 1600 K ≤ 1 := by
  have dp : 0 < d := by linarith
  have bp : 0 < B := by linarith
  have decay : risk b 1600 K ≤ (d^27)⁻¹ := by
    unfold risk
    rw [← exp_log (show 0 < d^27 by positivity),← exp_neg,log_pow,exp_le_exp]
    norm_num
    linarith only [growth]
  have a : 2*B*d+1 ≤ 3*d^7 := by
    have h : 1 ≤ d^7 := one_le_pow₀ (by linarith : 1 ≤ d)
    linarith only [h,mul_le_mul_of_nonneg_right hi dp.le]
  have c : 4*B+1 ≤ 5*d^6 := by linarith
  have nn : 0 ≤ risk b 1600 K := (exp_pos _).le
  calc
    _ ≤ 4*(3*d^7)^2*(2*d^6)*(5*d^6)*(d^27)⁻¹ := by gcongr
    _ = 360/d := by field_simp; ring
    _ ≤ 1 := (div_le_one dp).mpr hd

theorem mean_bound (dp : 0 < d) (bp : 0 < b) (kp : 0 < K) (big : 0 < B)
    (small : b*p*log d*K^2 ≤ 1) :
    128*b^2*p*d*(2*(((10:ℝ)^12)⁻¹*log d/d)*B)/B ≤ b/(400000*1600*K^2) := by
  field_simp
  linarith only [small]

end
end ABSS.Label
