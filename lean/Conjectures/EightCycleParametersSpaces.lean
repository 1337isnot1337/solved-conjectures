import Conjectures.EightCycleParameters
import Conjectures.EightCycleSpaces

/-! The matrix-space construction has enough room for each color
and for all disjoint tests simultaneously. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

open Shifts

variable {k p : ℕ}

theorem colors_pos (k : ℕ) : 0 < colors k := by
  unfold colors
  have := E_pos k
  positivity

theorem field_size (k : ℕ) (hp : 1 < p) : 2 * (p^colors k)^2 ≤ p^B k := by
  have h := E_pos k
  refine (Nat.mul_le_mul_right _ hp).trans ?_
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right hp.le (by unfold colors B; omega)

theorem tests_fit (k : ℕ) (hp : 1 < p) :
    2 * (p^B k)^((k+1)^2) * ((p^colors k)^2)^escape k * 2^escape k <
    (p^B k)^escape k := by
  refine lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp))
    (Nat.pow_le_pow_left hp (escape k))) ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_succ',← pow_add,← pow_add]
  apply pow_lt_pow_right₀ hp
  unfold B colors escape
  have h : 1 ≤ E k := E_pos k
  have a : 0 < (k+1)^2 := by positivity
  nlinarith only [a,Nat.mul_le_mul_right ((k+1)^2) h]

theorem spaces_at (hk : 0 < k) (hp : 1 < p) (large : 2*escape k+1 < p)
    {F : Type} [Fintype F] [Field F] (card : Fintype.card F = p^B k) :
    Nonempty (System (Fin (p^colors k)) F (Mat (Fin k) F)
      (p^J k * p^E k) (2*escape k)) := by
  have fit := field_size k hp
  have code : Fintype.card (Fin (p^colors k)) ≤ Fintype.card F := by
    rw [Fintype.card_fin,card]
    apply Nat.pow_le_pow_right hp.le
    unfold B colors
    omega
  let a := (Function.Embedding.nonempty_of_card_le code).some
  have size : p^J k * p^E k = Fintype.card F ^ (Fintype.card (Fin k))^2 := by
    rw [Fintype.card_fin,card,budget_power hk]
  rw [size]
  refine spaces a a.injective ?_ ?_ ?_
  · rw [Fintype.card_fin]
    exact large.trans_le (Nat.le_self_pow (colors_pos _).ne' _)
  · rw [Fintype.card_fin,Fintype.card_fin,card]
    exact fit.trans (Nat.le_self_pow hk.ne' _)
  · rw [Fintype.card_fin,Fintype.card_fin,card]
    exact tests_fit k hp

end
end EightCycle.Power
