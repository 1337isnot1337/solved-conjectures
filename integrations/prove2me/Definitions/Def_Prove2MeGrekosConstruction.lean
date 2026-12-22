import Mathlib

namespace Prove2MeGrekosConstruction

def covers (h : ℕ) (A : Set ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ x : Fin h → ℕ, (∀ i, x i ∈ A) ∧ ∑ i, x i = n

end Prove2MeGrekosConstruction
