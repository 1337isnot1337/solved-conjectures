import Conjectures.EightCycleParametersModel

/-! From the explicit base graph order to a fixed power of y. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

open Base

def baseCost := 2*(2*32^8+1)^4

theorem frame_bound {f : ℕ} (hf : 0 < f) :
    Fintype.card (Ground f) ≤ baseCost * f^64 := by
  have hi : amp f ≤ 32 * f^2 := by
    unfold amp
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show f+1 ≤ 2*f by omega) _)).trans_eq ?_
    ring
  have m : modulus f ≤ (2*32^8+1)*f^16 := by
    have pos : 0 < f^16 := by positivity
    have a := Nat.pow_le_pow_left hi 8
    unfold modulus scale
    linarith only [pos,a]
  exact (order f).trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left m 4)).trans_eq
    (by unfold baseCost; ring))

theorem order_at {k U p y : ℕ} (hp : 0 < p) (upper : p ≤ 2*y^P k U)
    (room : 2^box k ≤ y) (slack : baseCost ≤ y) :
    rawOrder p k U y ≤ y^vertices k U := by
  unfold rawOrder
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (frame_bound (show 0 < p^colors k by positivity)))).trans ?_
  calc
    _ = baseCost * p^box k * y^area k U := by
      unfold box
      rw [pow_add,pow_add,pow_mul,pow_mul]
      ring
    _ ≤ y * y^(P k U * box k+1) * y^area k U :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul slack (prime_power upper room))
    _ = _ := by
      rw [← pow_succ',← pow_add,vertices]
      congr 1
      omega

end
end EightCycle.Power
