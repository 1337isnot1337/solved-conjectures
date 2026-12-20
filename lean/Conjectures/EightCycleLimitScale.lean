import Conjectures.EightCycleLimitBound
import Conjectures.EightCycleParametersModel

/-! Keeping a full power of y below the square of the density
even after rounding the prime and the final order. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

variable {p k U y : ℕ}

theorem degree_at (hu : 0 < U) (lower : y^P k U < p) :
    y^(density k U+2) ≤ p^one k * y^area k U := by
  rw [degree_eq hu,numerator,pow_add,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lower.le _)

theorem limit_at (hu : 0 < U) (hy : 1 < y) (scale : 10 ≤ P k U)
    (lower : y^P k U < p) (upper : p ≤ 2*y^P k U) (room : 2^one k ≤ y)
    (slack : cost (2*escape k) (rectangle k U) ≤ y) :
    rawLimit p k U y ≤ y^(2*density k U-1) := by
  have le : y^10 ≤ p^E k := (Nat.pow_le_pow_right hy.le scale).trans
    (lower.le.trans (Nat.le_self_pow (E_pos k).ne' _))
  have b := limit_bound (2*escape k) (p^J k) (y^area k U) (rectangle k U)
    (by positivity) le
  have c : (p^E k)^3 = p^colors k := by rw [← pow_mul,colors,mul_comm]
  rw [c,← pow_add p (colors k) (J k)] at b
  have upper' : p^one k * y^area k U ≤ y^(density k U+2+1) := by
    refine (Nat.mul_le_mul_right _ (prime_power upper room)).trans_eq ?_
    rw [← pow_add,degree_eq hu,numerator]
    congr 1
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < y^10 by positivity)
  refine b.trans ((Nat.mul_le_mul slack (Nat.pow_le_pow_left upper' 2)).trans ?_)
  rw [← pow_mul,← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right hy.le (by omega)

end
end EightCycle.Power
