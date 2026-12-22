import Conjectures.UlamManyProfile

/-! The upper tail of the potential is bounded by the independent permutation estimate. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem rate_log (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) :
    rate k n * log n = threshold (k-1) n ^ 2 := by
  obtain _ | k := k
  · omega
  exact many_rate hn (show 3 ≤ k by omega)

theorem rate_identity (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) :
    rate k n * (pivot k n/(n:ℝ)^3)^(k-1) = 1 := by
  apply mul_right_cancel₀ (log_pos hn).ne'
  rw [mul_right_comm,rate_log hk hn,scale_base hn,one_mul]

theorem rate_pos (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) : 0 < rate k n :=
  pos_of_mul_pos_left (show 0 < rate k n*log n by
    rw [rate_log hk hn]; exact pow_pos (threshold_pos hn _) _) (log_pos hn).le

theorem far (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) (hi : pivot k n ≤ (m:ℝ)) :
    need m (pivot k n) (rate k n) ≤ m*p n m ^ (k-1) := by
  have pp := pivot_pos hn k
  have pn : 0 < (n:ℝ) := by linarith
  have pt := rate_pos hk hn
  have pu : 1 ≤ ratio k n m :=
    one_le_rpow ((one_le_div pp).mpr hi) (by norm_num)
  have e : p n m = ratio k n m ^ 6 * (pivot k n/(n:ℝ)^3) := by
    rw [← mul_div_assoc,ratio_six hn,p]
  change (m:ℝ)/rate k n * max (ratio k n m) (ratio k n m)⁻¹ ≤ _
  rw [max_eq_left ((inv_le_one_of_one_le₀ pu).trans pu),div_mul_eq_mul_div,
    div_le_iff₀ pt,e,mul_pow,← pow_mul]
  calc
    _ ≤ (m:ℝ)*ratio k n m ^ (6*(k-1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      simpa only [pow_one] using pow_le_pow_right₀ pu (show 1 ≤ 6*(k-1) by omega)
    _ = _ := by
      rw [mul_assoc (m:ℝ) (_ * _),mul_assoc (ratio k n m ^ _),
        mul_comm _ (rate k n),rate_identity hk hn,mul_one]

theorem scaled_need (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) (hm : 0 < m)
    (hi : (m:ℝ) ≤ pivot k n) :
    need m (pivot k n) (rate k n) = s m * log n * ratio k n m ^ 3 := by
  have pt := rate_pos hk hn
  have pu := ratio_pos hn hm k
  have small := ratio_le hn hi
  change (m:ℝ)/rate k n * max (ratio k n m) (ratio k n m)⁻¹ = _
  rw [max_eq_right (small.trans ((one_le_inv₀ pu).mpr small)),div_mul_eq_mul_div,
    div_eq_iff pt.ne',scale_s hn k]
  have e := ratio_six hn k m
  unfold pivot at e
  have r := rate_log hk hn
  field_simp
  linarith only [e,congrArg (fun y : ℝ =>
    ratio k n m ^ 6 * threshold (k-1) n * y) r]

theorem early (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) (hm : 0 < m)
    (hi : (m:ℝ) ≤ pivot k n) (lo : (m:ℝ) ≤ pivot k n/(log n)^2) :
    need m (pivot k n) (rate k n) ≤ s m := by
  have pl := log_pos hn
  have pu := ratio_pos hn hm k
  have pp := pivot_pos hn k
  rw [scaled_need hk hn hm hi,mul_assoc]
  apply mul_le_of_le_one_right (s_pos hm).le
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,one_pow]
  apply (mul_le_mul_iff_left₀ pp).mp
  rw [mul_assoc,ratio_six hn,one_mul,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp lo

end
end Ulam.Many
