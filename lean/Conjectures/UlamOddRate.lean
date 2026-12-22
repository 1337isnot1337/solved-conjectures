import Conjectures.UlamOddDefs

/-! The scale parametrizes the edge count, independently of the input systems. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real

variable {n m : ℕ}

theorem scale_pos (hn : 0 < n) (hm : 0 < m) (d : ℕ) : 0 < scale d n m := by
  unfold scale
  positivity

theorem scale_pow (hn : 0 < n) (d m : ℕ) : (n:ℝ)^d*(scale d n m)^(d+1) = m := by
  have h : 0 ≤ (m:ℝ)/(n:ℝ)^d := by positivity
  rw [scale, ← rpow_mul_natCast h, Nat.cast_add, Nat.cast_one,
    one_div, inv_mul_cancel₀ (by positivity), rpow_one, mul_div_cancel₀ _ (by positivity)]

theorem random_value (hn : 0 < n) (d m : ℕ) :
    (m:ℝ)^2/(n:ℝ)^(arity d) = scale d n m * (scale d n m)^(arity d) / n := by
  have id : (scale d n m^(d+1))^2 = scale d n m * (scale d n m)^(arity d) := by
    rw [← pow_mul, ← pow_succ', show (d+1)*2 = arity d + 1 by unfold arity; omega]
  calc
    _ = ((n:ℝ)^d * scale d n m^(d+1))^2 / (n:ℝ)^(arity d) := by rw [scale_pow hn]
    _ = _ := by
      rw [mul_pow,id,← pow_mul,mul_comm d 2,arity,pow_succ]
      field_simp
      ring

end
end Ulam.Odd
