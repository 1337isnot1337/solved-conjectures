import HookLongTop
import HookLongInitial

/-! # The terms leaving a small residual index -/

namespace HookAudit.Long
open Finset Forms Formula

variable {m n k : ℕ} {a : Seq}

def middle (n : ℕ) := Icc (n/3) (n/2)

theorem small_sum (size : 500 ≤ m) (wide : 40*m ≤ n) (high : 9*n ≤ 10*k)
    (prod : factors (second m 0) a = factors ((numbers n).drop (n-2*m)) HookAudit.start)
    (pa : ∀ j < k, 0 ≤ a j) :
    lowSum n (E m n) a k ≤ 16*(m:ℤ)*(∑ u ∈ middle n, a u) := by
  let T := middle n
  let U := Icc (k-n/4) k
  have mass' : 0 ≤ ∑ u ∈ T, a u := by
    refine sum_nonneg ?_
    intro u hu
    have := mem_Icc.mp hu
    exact pa _ (by omega)
  have lower : n ≤ 8*T.card := by
    rw [show T.card = n/2+1-n/3 by simp [T,middle,Nat.card_Icc]]
    omega
  have cost' : (∑ i ∈ U, E m n i) ≤ (T.card:ℤ)*(16*m) := by
    refine (E_window wide k).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left
      (show (n:ℤ) ≤ 8*T.card by exact_mod_cast lower) (Nat.cast_nonneg (α := ℤ) m)]
  apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℤ) by omega)
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cost' mass')
  have sub : U ⊆ range (k+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  rw [lowSum,← sum_subset sub,mul_sum,sum_mul]
  · apply sum_le_sum
    intro i hi
    have h := mem_Icc.mp hi
    have l := mass_nonneg (top m n) i
    change 0 ≤ E m n i at l
    split
    next low =>
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ l
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum ?_
      intro j hj
      have f := mem_Icc.mp hj
      exact initial_move wide (by omega) prod (by omega) f.2
    rw [mul_zero]
    exact mul_nonneg l mass'
  intro i hi out
  have x := mem_range.mp hi
  have y := mt mem_Icc.mpr out
  exact ite_eq_right (by omega)

theorem low_test (size : 500 ≤ m) (wide : 40*m ≤ n)
    (prod : factors (second m 0) a = factors ((numbers n).drop (n-2*m)) HookAudit.start)
    (pa : ∀ j < k, 0 ≤ a j)
    (gain : ∀ i : ℕ, 2*n ≤ 5*i → 64*(m:ℤ)*(2*(k:ℤ))^8 ≤ iterate (B m) 8 i) :
    4*(2*(k:ℤ))^8 * lowSum n (E m n) a k ≤ conv (iterate (B m) 8) a k := by
  rw [conv_comm,conv]
  have good (j) (hj : j ∈ range (k+1)) :
      0 ≤ a j * iterate (B m) 8 (k-j) := by
    have h := mem_range.mp hj
    by_cases z : j = k
    · rw [z,Nat.sub_self,iterate_zero (show B m 0 = 0 from mass_zero _) 8,mul_zero]
    exact mul_nonneg (pa _ (by omega)) (iterate_nonneg (mass_nonneg _) _ _)
  by_cases high : 9*n ≤ 10*k
  · have sub : middle n ⊆ range (k+1) := by
      intro u hu
      have h := mem_Icc.mp hu
      exact mem_range.mpr (by omega)
    refine (mul_le_mul_of_nonneg_left (small_sum size wide high prod pa)
      (by positivity : 0 ≤ 4*(2*(k:ℤ))^8)).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => good _ hj))
    rw [← mul_assoc,mul_sum]
    apply sum_le_sum
    intro u hu
    have h := mem_Icc.mp hu
    rw [mul_comm (a u)]
    apply mul_le_mul_of_nonneg_right _ (pa _ (by omega))
    refine le_trans ?_ (gain _ (by omega))
    exact le_of_eq (by ring)
  have no : lowSum n (E m n) a k = 0 := by
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    simp [E_early wide (show 20*j < 19*n by omega)]
  rw [no,mul_zero]
  exact sum_nonneg good

end HookAudit.Long
