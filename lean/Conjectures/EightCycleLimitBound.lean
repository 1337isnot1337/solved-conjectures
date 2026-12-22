import Conjectures.EightCycleUpper
import Conjectures.EightCyclePrime

/-! After division by the squared numerator, the cost is bounded by
an explicit constant divided by b. This is the power saving. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

open Shifts

def cost (R n : ℕ) := (1+2*(R+1))*(side (2*R) n+1)+2

theorem limit_bound (R N A n : ℕ) {Q b : ℕ} (hb : 0 < b) (le : b ≤ Q) :
    Net.limit (Q^3) (N*Q) R N A Q b n * b ≤ cost R n * (Q^3*N*A)^2 := by
  have m : 1 ≤ Q := hb.trans_le le
  have h : Q*b ≤ Q^3 :=
    (Nat.mul_le_mul_left Q le).trans (by rw [← sq]; exact Nat.pow_le_pow_right m (by decide))
  have a : (Q^3 + 2*(R+1)*Q^3) * Net.cap R n (N*Q) A * b ≤
      (1+2*(R+1))*(side (2*R) n+1)*(Q^3*N*A)^2 := by
    unfold Net.cap
    calc
      _ = ((1+2*(R+1))*(side (2*R) n+1)*Q^5*N^2*A^2)*b := by ring
      _ ≤ ((1+2*(R+1))*(side (2*R) n+1)*Q^5*N^2*A^2)*Q := Nat.mul_le_mul_left _ le
      _ = _ := by ring
  have d : (N*Q + Q^3*(N/b)) * (A*(Q^3*N*A)) * b ≤ 2*(Q^3*N*A)^2 := by
    have step : (N*Q + Q^3*(N/b))*b ≤ 2*(Q^3*N) := by
      rw [add_mul,mul_assoc,mul_assoc]
      linarith only [Nat.mul_le_mul_left N h,
        Nat.mul_le_mul_left (Q^3) (Nat.div_mul_le_self N b)]
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ step).trans_eq (by ring)
  rw [Net.limit,add_mul,cost,add_mul (b:=2)]
  exact add_le_add a d

end
end EightCycle.Power
