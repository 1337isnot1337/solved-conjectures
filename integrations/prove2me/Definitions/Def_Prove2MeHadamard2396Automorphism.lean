import Mathlib

namespace Prove2MeHadamard2396Automorphism

def sign (b : Bool) : ℤ := if b then 1 else -1

def Hadamard {n : ℕ} (H : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i ≠ j → (∑ k, sign (H i k)*sign (H j k))=0

structure SignedAction (n : ℕ) where
  row : Equiv.Perm (Fin n)
  col : Equiv.Perm (Fin n)
  rowSign : Fin n → Bool
  colSign : Fin n → Bool

def Preserves {n : ℕ} (H : Fin n → Fin n → Bool) (a : SignedAction n) : Prop :=
  ∀ i j : Fin n, sign (a.rowSign i)*sign (a.colSign j)*sign (H (a.row i) (a.col j))=sign (H i j)

end Prove2MeHadamard2396Automorphism
