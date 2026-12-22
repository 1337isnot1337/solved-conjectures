import Conjectures.UlamTwoThreshold
import Conjectures.UlamRange

/-! The common-piece rate pays the potential at a single transition, using the permutation term above the transition and the logarithmic term below it. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {n m : ℕ} {H : Fin 2 → System (Fin n)} {F : System (Fin n)}
  {t x u c : ℝ}


theorem log_factor (pu : 0 < u) (small : u ≤ 1)
    (identity : n*log n/t^3 = (u⁻¹)^9) :
    u^2*denom n t ≤ 10 := by
  have one := (one_le_inv₀ pu).mpr small
  have le : 1 ≤ (u⁻¹)^9 := one_le_pow₀ one
  have d : denom n t ≤ 10*u⁻¹ := by
    rw [denom,identity,max_eq_right (log_nonneg le),log_pow]
    push_cast
    linarith only [one,log_le_self (show 0 ≤ u⁻¹ by positivity)]
  calc
    _ ≤ u^2*(10*u⁻¹) := mul_le_mul_of_nonneg_left d (sq_nonneg _)
    _ = 10*u := by field_simp
    _ ≤ _ := by linarith

theorem budget_le (pn : 1 < (n:ℝ)) (hl : 1 ≤ log n)
    (hm : 0 < m) (eq : t = sqrt ((m:ℝ)/n)) :
    need m (pivot n) (rate 2 n) ≤ 10*twoRate n t := by
  obtain ⟨u,pu,pay,cube,identity⟩ := scaled pn hm eq
  have pt : 0 < t := by
    have nn : 0 < (n:ℝ) := by linarith
    rw [eq]
    positivity
  have pl : 0 < log n := by linarith
  have pd : 0 < denom n t := by linarith [denom_one n t]
  obtain ⟨one,rand,share⟩ := Examples.rate_bounds hl pt.le
  rw [pay]
  rcases le_total u 1 with small | high
  · rw [max_eq_right (small.trans ((one_le_inv₀ pu).mpr small))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left share (by norm_num : (0:ℝ) ≤ 10))
    rw [show t*log n*u^3*u⁻¹ = t*log n*u^2 by field_simp,
      ← mul_div_assoc,le_div_iff₀ pd]
    linarith only [mul_le_mul_of_nonneg_left (log_factor pu small identity)
      (show 0 ≤ t*log n by positivity)]
  rw [max_eq_left ((inv_le_one_of_one_le₀ high).trans high)]
  have inc := pow_le_pow_right₀ high (by decide : 4 ≤ 9)
  linarith only [one,cube,rand,mul_le_mul_of_nonneg_left inc
    (show 0 ≤ t*log n by positivity)]

end
end Ulam.Duo
