import Conjectures.UlamOddSavings

/-! Uniform overlap buys the potential drop. Below the transition the logarithm loses at most one power of the scale ratio. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real
variable {n m d : ℕ}

theorem budget_le (hd : 2 ≤ d) (hn : 1 < (n:ℝ)) (hm : 0 < m) :
    need m (pivot d n) (rate d n) ≤ (1+(arity d:ℝ))*twoRate d n m := by
  obtain ⟨x,u,px,pu,six,pay,rand,ident⟩ := scaled hn hm d
  have pt := scale_pos (show 0 < n by exact_mod_cast (zero_lt_one.trans hn)) hm d
  have hl := log_pos hn
  have pd := lt_of_lt_of_le zero_lt_one (denom_one d n (scale d n m))
  have nz : 0 ≤ scale d n m * log n / denom d n (scale d n m) := by positivity
  have rand0 : 0 ≤ (m:ℝ)^2 / (n:ℝ)^(arity d) := by positivity
  rw [pay]
  rcases le_total x 1 with low | high
  · have xi := (one_le_inv₀ px).mpr low
    have den : x * denom d n (scale d n m) ≤ 1 + (arity d:ℝ) := by
      rw [denom,ident,max_eq_right (log_nonneg (one_le_pow₀ xi)),log_pow]
      have h := mul_le_mul_of_nonneg_left (log_le_self (by positivity : 0 ≤ x⁻¹)) px.le
      rw [mul_inv_cancel₀ px.ne'] at h
      linarith only [low,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (arity d))]
    calc
      _ ≤ scale d n m*log n*x := mul_le_mul_of_nonneg_left (down hd px pu six low)
          (by positivity)
      _ ≤ (1+(arity d:ℝ))*(scale d n m*log n / denom d n (scale d n m)) := by
        rw [← mul_div_assoc,le_div_iff₀ pd]
        linarith only [mul_le_mul_of_nonneg_left den (show 0 ≤ scale d n m*log n by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  calc
    _ ≤ (m:ℝ)^2/(n:ℝ)^(arity d) := by
      rw [rand]
      exact mul_le_mul_of_nonneg_left (up pu six high) (by positivity)
    _ ≤ twoRate d n m := by unfold twoRate; linarith only [nz]
    _ ≤ _ := le_mul_of_one_le_left (by unfold twoRate; positivity)
      (le_add_of_nonneg_right (Nat.cast_nonneg _))

end
end Ulam.Odd
