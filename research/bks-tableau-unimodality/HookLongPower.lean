import HookQuadratic

/-!
# Iterating the lower bound in a logarithmic recurrence

The iterate with parameter r has r+1 factors. A bound for two
factors and a lower bound on the mass of a short interval give
a bound for nine factors.
-/

namespace HookAudit.Long
open Finset Forms

def iterate (b : Seq) : ℕ → Seq
  | 0 => b
  | r+1 => conv (iterate b r) b

variable {b a : Seq} {k i m : ℕ}

theorem iterate_zero (zero : b 0 = 0) (r : ℕ) : iterate b r 0 = 0 := by
  cases r with
  | zero => exact zero
  | succ r => simp [iterate,conv,zero]

theorem iterate_nonneg (pos : 0 ≤ b) (r : ℕ) : 0 ≤ iterate b r := by
  induction r with
  | zero => exact pos
  | succ r ih =>
    intro i
    change 0 ≤ conv (iterate b r) b i
    exact sum_nonneg fun j _ => mul_nonneg (ih j) (pos (i-j))

theorem iterate_upper (pos : 0 ≤ b) (zero : b 0 = 0)
    (step : ∀ j < k, conv b a j ≤ 2*(k:ℤ)*a j) (r : ℕ) :
    conv (iterate b r) a k ≤ (2*(k:ℤ))^r * conv b a k := by
  induction r with
  | zero => simp [iterate]
  | succ r ih =>
    rw [iterate,conv_assoc,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [conv,conv,mul_sum]
    apply sum_le_sum
    intro j hj
    have v := mem_range.mp hj
    by_cases z : j = 0
    · simp [z,iterate_zero zero]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (step _ (by omega)) (iterate_nonneg pos r _)

theorem iterate_lower (pos : 0 ≤ b)
    (init : ∀ j, i ≤ 2*j → (m:ℤ)^2*j ≤ 262144*conv b b j)
    (base : (m:ℤ)*i ≤ 30*(∑ x ∈ range (i/14+1), b x))
    (r : ℕ) (le : r ≤ 7) (j : ℕ) (large : i ≤ j+(7-r)*(i/14)) :
    ((m:ℤ)*i)^r*m^2*i ≤ 524288*30^r*iterate b (r+1) j := by
  induction r generalizing j with
  | zero =>
    have hi : i ≤ 2*j := by omega
    have d := init j hi
    have c := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hi) (sq_nonneg (m:ℤ))
    simp only [iterate,pow_zero,one_mul,mul_one]
    push_cast at c
    nlinarith only [d,c]
  | succ r ih =>
    let V := ((m:ℤ)*i)^r*m^2*i
    let C : ℤ := 524288*30^r
    have h : (∑ x ∈ range (i/14+1), b x)*V ≤ C*conv b (iterate b (r+1)) j := by
      rw [sum_mul,conv,mul_sum]
      have size : i/14 ≤ j := by
        have := Nat.mul_le_mul_right (i/14) (by omega : 7-(r+1) ≤ 6)
        omega
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono
        (Nat.succ_le_succ size)) (fun x _ _ =>
          mul_nonneg (by unfold C; positivity)
            (mul_nonneg (pos _) (iterate_nonneg pos _ _))))
      apply sum_le_sum
      intro x hx
      rw [mul_left_comm C]
      have l := mem_range.mp hx
      have y : i ≤ j-x+(7-r)*(i/14) := by
        rw [show 7-r = 7-(r+1)+1 by omega,Nat.add_mul,one_mul]
        omega
      exact mul_le_mul_of_nonneg_left (ih (by omega) _ y) (pos _)
    have l := mul_le_mul_of_nonneg_right base (show 0 ≤ V by unfold V; positivity)
    rw [iterate,conv_comm,pow_succ,pow_succ (30:ℤ)]
    unfold V C at *
    nlinarith only [h,l]

end HookAudit.Long
