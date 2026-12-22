import Conjectures.Erdos1032Batch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Separate a binary word into its row and position digits. -/

namespace Erdos1032.Scale
open Finset
open scoped Classical
noncomputable section

theorem word_count (k : ℕ) : Fintype.card (Word k) = 2^k := by
  change Fintype.card (Fin k → Bool) = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

def number (k : ℕ) : Word k ≃ Fin (2^k) :=
  Fintype.equivFinOfCardEq (word_count k)

def breakAt (u h : ℕ) : Fin (u+h) ≃ Fin u ⊕ Fin h :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin])

def digits (u h : ℕ) : Word (u+h) ≃ Word u × Word h where
  toFun x := (fun i => x ((breakAt u h).symm (.inl i)),
    fun i => x ((breakAt u h).symm (.inr i)))
  invFun y := fun i => Sum.elim y.1 y.2 (breakAt u h i)
  left_inv := by
    intro x
    funext i
    obtain ⟨j|j,rfl⟩ := (breakAt u h).symm.surjective i <;> simp
  right_inv := by
    intro y
    ext i <;> simp

def bit (u h : ℕ) (i : Fin (u+h)) : Bool :=
  Sum.elim (fun _ => true) (fun _ => false) (breakAt u h i)

theorem split (u h : ℕ) (x y : Word (u+h)) :
    digits u h (fun i => if bit u h i then x i else y i) =
    ((digits u h x).1,(digits u h y).2) := by
  ext i <;> simp [digits,bit]

end
end Erdos1032.Scale
