import Conjectures.UlamOddRate

/-! Outside the middle interval, the logarithmic term follows from either the linear estimate or the permutation bound. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real

variable {d n m : ℕ} {t : ℝ}

theorem eps_pos (d : ℕ) : 0 < eps d := by
  unfold eps alpha arity
  positivity

theorem small_log (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n) (pt : 0 < t)
    (small : t ≤ (n:ℝ)^(1/(arity d:ℝ)-eps d)) :
    eps d * (arity d:ℝ) * (t*log n/denom d n t) ≤ t := by
  have pn : 0 < (n:ℝ) := by linarith
  have pl : 0 < log n := by linarith
  have pr : 0 < (arity d:ℝ) := by unfold arity; positivity
  have up := log_le_log pt small
  rw [log_rpow pn] at up
  have den : eps d * (arity d:ℝ) * log n ≤ denom d n t := by
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)))
    rw [log_div (by positivity) (by positivity),log_mul pn.ne' pl.ne',log_pow]
    have id : (arity d:ℝ) * ((1/(arity d:ℝ)-eps d)*log n) =
        log n - eps d * (arity d:ℝ) * log n := by field_simp
    linarith only [id,mul_le_mul_of_nonneg_left up pr.le,log_nonneg hl]
  rw [← mul_div_assoc,div_le_iff₀ (lt_of_lt_of_le zero_lt_one (denom_one d n t))]
  linarith only [mul_le_mul_of_nonneg_left den pt.le]

theorem large_log (hn : 0 < n) (hm : 0 < m)
    (large : n*log n ≤ scale d n m^(arity d)) :
    scale d n m*log n/denom d n (scale d n m) ≤ (m:ℝ)^2/(n:ℝ)^(arity d) := by
  have pt := scale_pos hn hm d
  have den := denom_one d n (scale d n m)
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one den)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) den)
  rw [random_value hn,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left large pt.le]

end
end Ulam.Odd
