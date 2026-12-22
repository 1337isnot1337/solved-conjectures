import Conjectures.EightCycleParametersSpaces

/-! Choose a fixed forbidden rectangle large enough that y colors
suffice for all matrices, as the field size grows. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

open Shifts

theorem population_at {k p : ℕ} {F : Type} [Fintype F] (card : Fintype.card F = p^B k) :
    Fintype.card (Mat (Fin k) F) = p^row k := by
  rw [population,Fintype.card_fin,card,row,pow_mul]

theorem rectangles_at {M : Type} [Fintype M] {y k U : ℕ} (hy : 1 < y)
    (bound : Fintype.card M ≤ y^(P k U * row k + 1)) :
    (Fintype.card (M × M) ^ rectangle k U)^2 * y < y^(rectangle k U * rectangle k U) := by
  rw [Fintype.card_prod,← sq]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left bound _) _) _)) ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_succ]
  apply pow_lt_pow_right₀ hy
  unfold rectangle
  nlinarith

end
end EightCycle.Power
