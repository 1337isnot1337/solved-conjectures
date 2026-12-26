import Mathlib

namespace Prove2MeErdosNathansonSquarefreePartitions

def positiveSquarefreeIntegers : Set ℕ := {n : ℕ | 0 < n ∧ Squarefree n}

def IsAsymptoticBasisOfOrderTwo (S : Set ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ x ∈ S, ∃ y ∈ S, x + y = n

end Prove2MeErdosNathansonSquarefreePartitions
