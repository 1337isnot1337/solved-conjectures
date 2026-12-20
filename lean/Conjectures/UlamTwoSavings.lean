import Conjectures.UlamRegime

/-! Outside the middle range the logarithmic term is paid by the star or random overlap estimate. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m : ℕ} {H : Fin 2 → System (Fin n)} {F : System (Fin n)}
  {t x u c : ℝ}


theorem below (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n) (pt : 0 < t)
    (small : t ≤ (n:ℝ)^(1/3-1/1000:ℝ)) :
    1/1000*(t*log n/denom n t) ≤ t/2 := by
  have pn : 0 < (n:ℝ) := by linarith
  have pl : 0 < log n := by linarith
  have a := log_le_log pt small
  rw [log_rpow pn] at a
  have k : log ((n:ℝ)*log n/t^3) =
      log n + log (log n) - 3*log t := by
    rw [log_div (by positivity) (by positivity),log_mul pn.ne' pl.ne',log_pow]
    norm_num
  have d : 3/1000*log n ≤ denom n t := by
    unfold denom
    rw [k]
    linarith only [a,log_nonneg hl,le_max_right (0:ℝ) (log n + log (log n) - 3*log t)]
  rw [← mul_div_assoc,div_le_iff₀ (by linarith [denom_one n t])]
  linarith only [mul_le_mul_of_nonneg_left d pt.le,show 0 < t*log n by positivity]

theorem above (hn : 0 < (n:ℝ)) (hl : 1 ≤ log n) (pt : 0 < t)
    (large : n*log n ≤ t^3) :
    t*log n/denom n t ≤ t^4/n := by
  have pl : 0 < log n := by linarith
  have d := denom_one n t
  calc
    _ ≤ t*log n := div_le_self (by positivity) d
    _ ≤ _ := by
      rw [le_div_iff₀ hn]
      linarith only [mul_le_mul_of_nonneg_left large pt.le]

end
end Ulam.Duo
