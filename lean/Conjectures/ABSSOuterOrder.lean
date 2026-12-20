import Conjectures.ABSSOuterGraph

/-! For large d the logarithmic hypothesis already supplies the base group size. -/

namespace ABSS.Outer
open Finset
open scoped Classical
noncomputable section

open Real Filter

variable {d D C n t : ℝ}

theorem log_scale : ∀ᶠ d : ℝ in atTop,
    log (2+d) ≤ 2*log d ∧ d^(1.8:ℝ)*log (2+d) ≤ d*d := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 0.2 by norm_num)).const_mul_left (2:ℝ)
  filter_upwards [eventually_ge_atTop (2:ℝ),h.eventuallyLE] with d hd expbound
  have dp : 0 < d := by linarith
  have nn := log_nonneg (show 1 ≤ d by linarith)
  have a : log (2+d) ≤ 2*log d := by
    have b := log_le_log (show 0 < 2+d by positivity) (show 2+d ≤ d^2 by nlinarith)
    simpa only [log_pow,Nat.cast_ofNat] using b
  have b : 2*log d ≤ d^(0.2:ℝ) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 2*log d by positivity),
      abs_of_nonneg (show 0 ≤ d^(0.2:ℝ) by positivity)] using expbound
  refine ⟨a,(mul_le_mul_of_nonneg_left (a.trans b) (by positivity)).trans_eq ?_⟩
  rw [← rpow_add dp,show (1.8:ℝ)+0.2 = 2 by norm_num,rpow_two,sq]

theorem logpos (one : 1 ≤ d) : 0 < log (2+d) := log_pos (by linarith)

theorem room (small : d ≤ t) (large : 5*log (2+t) ≤ C) (one : 1 ≤ d)
    (big : d ≤ D) (size : C*D*d/log (2+d) ≤ n) : 2+2*D*d < n := by
  have dp := zero_lt_one.trans_le one
  have prod : 1 ≤ D*d := one_le_mul_of_one_le_of_one_le (one.trans big) one
  have size' : 5*D*d ≤ n := by
    apply le_of_mul_le_mul_right _ (logpos one)
    have h := log_le_log (show 0 < 2+d by positivity) (show 2+d ≤ 2+t by linarith)
    have c : 5*log (2+d) ≤ C := by linarith
    linarith only [mul_le_mul_of_nonneg_right c (zero_le_one.trans prod),
      (div_le_iff₀ (logpos one)).mp size]
  linarith

end
end ABSS.Outer
