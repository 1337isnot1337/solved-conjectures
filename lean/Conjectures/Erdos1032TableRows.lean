import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

namespace Erdos1032.Table
open Finset Function
open scoped Classical

variable {B : Type} [Fintype B] (P : B → Type) [∀ b, Fintype (P b)] {H l : ℕ}

def chunks (l : ℕ) (b : B) := Fintype.card (P b)/l + 1

theorem rows (hl : 0 < l)
    (h : Fintype.card B*l + (∑ b, Fintype.card (P b)) ≤ H*l) :
    Nonempty ((Σ b, Fin (chunks P l b)) ↪ Fin H) := by
  apply Embedding.nonempty_of_card_le
  rw [Fintype.card_sigma,Fintype.card_fin]
  simp only [Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_right _ hl
  apply le_trans _ h
  have c : Fintype.card B*l = ∑ _ : B, l := by simp [nsmul_eq_mul]
  rw [sum_mul,c,← sum_add_distrib]
  exact sum_le_sum fun b _ => by
    rw [chunks,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _

omit [Fintype B] in
theorem fit {R m : ℕ} (hR : 0 < R) (hm : 0 < m) (b : B) :
    Nonempty (P b ↪ Fin (chunks P (R*m) b) × Fin R × Fin m) := by
  apply Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,chunks]
  exact (Nat.lt_mul_div_succ _ (Nat.mul_pos hR hm)).le.trans_eq (Nat.mul_comm _ _)

end Erdos1032.Table
