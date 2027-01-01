import HookLongDouble
import HookLongScale
import HookLongSmall

/-! # Paying the numerator costs from the nine-fold convolution -/

namespace HookAudit.Long
open Finset Forms Formula

variable {m n i k : ℕ}

theorem high_cost (wide : 40*m ≤ n) (mid : 19*n ≤ 20*i) :
    (n:ℤ)*conv (cost n (E m n)) (B m) i ≤ 61*(m:ℤ)^2*i^3 := by
  have bound : 19*conv (cost n (E m n)) (B m) i ≤ 96*(i:ℤ)*conv (E m n) (B m) i := by
    rw [conv,conv,mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    have hi : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have e : 0 ≤ E m n j := mass_nonneg _ _
    have b : 0 ≤ B m (i-j) := mass_nonneg _ _
    rw [cost]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 19*((n:ℤ)+4*j) ≤ 96*i by omega) (mul_nonneg e b)]
  nlinarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℤ) n),
    mul_le_mul_of_nonneg_left (E_B wide i) (Nat.cast_nonneg (α := ℤ) i),
    show (0:ℤ) ≤ m^2*i^3 by positivity]

theorem gain_nine (big : 500 ≤ m) (wide : 40*m ≤ n) (limit : 1000*k ≤ m*n)
    (mid : 2*n ≤ 5*i) :
    6*(2*(k:ℤ))^7*m^2*i^3 ≤ (n:ℤ)^2*iterate (B m) 8 i := by
  have lower := iterate_lower (b := B m) (m := m) (i := i) (mass_nonneg _)
    (fun j h => divisor_pair big (show m ≤ j by omega))
    (B_mass (by omega) (by omega)) 7 le_rfl i (by simp)
  exact amplification (by positivity) (by omega) (by omega) (by positivity)
    (by exact_mod_cast limit) lower

theorem gain_high (big : 500 ≤ m) (wide : 40*m ≤ n) (limit : 1000*k ≤ m*n)
    (mid : 19*n ≤ 20*i) :
    500*(2*(k:ℤ))^7*m^2*i^3 ≤ (n:ℤ)^2*iterate (B m) 8 i := by
  have lower := iterate_lower (b := B m) (m := m) (i := i) (mass_nonneg _)
    (fun j h => divisor_pair big (show m ≤ j by omega))
    (B_mass (by omega) (by omega)) 7 le_rfl i (by simp)
  exact high_amplification (by positivity) (by omega) (by omega) (by positivity)
    (by exact_mod_cast limit) lower

theorem high_test (big : 500 ≤ m) (wide : 40*m ≤ n) (limit : 1000*k ≤ m*n)
    (i : ℕ) : 8*(2*(k:ℤ))^7 * conv (cost n (E m n)) (B m) i ≤
      (n:ℤ)*iterate (B m) 8 i := by
  by_cases mid : 19*n ≤ 20*i
  · exact large_absorb (by omega) (by omega) (by positivity)
      (gain_high big wide limit mid) (high_cost wide mid)
  have no : conv (cost n (E m n)) (B m) i = 0 := by
    apply sum_eq_zero
    intro j hj
    have h := mem_range.mp hj
    rw [cost,E_early wide (by omega),mul_zero,zero_mul]
  rw [no,mul_zero]
  exact mul_nonneg (by positivity) (iterate_nonneg (mass_nonneg _) _ _)

theorem long_positive (big : 500 ≤ m) (wide : 40*m ≤ n) (limit : 1000*k ≤ m*n)
    {a : Seq} (const : a 0 = 1)
    (prod : factors (second m 0) a = factors ((numbers n).drop (n-2*m)) HookAudit.start)
    (step : euler a = conv (B m - E m n) a) : 0 ≤ a k := by
  have h := strong_recurrence (n := n) (k := k) (b := B m) (e := E m n) (a := a)
    (by omega) (mass_nonneg _) (mass_zero _) (mass_nonneg _) (mass_zero _) const step
    (fun j _ le pa => low_test big wide prod pa (fun i hi =>
      small_absorb (by positivity) (by omega) (by omega) (by positivity)
        (by exact_mod_cast ((Nat.mul_le_mul_left 1000 le).trans limit))
        (gain_nine big wide ((Nat.mul_le_mul_left 1000 le).trans limit) hi)))
    (fun j _ le => high_test big wide ((Nat.mul_le_mul_left 1000 le).trans limit))
  exact (h k le_rfl).1

end HookAudit.Long
