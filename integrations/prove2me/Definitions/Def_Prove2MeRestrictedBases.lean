import Mathlib

namespace Prove2MeRestrictedBases

def coversThrough (A : Finset ℕ) (N : ℕ) : Prop :=
  ∀ n ≤ N, ∃ a ∈ A, ∃ b ∈ A, a + b = n

end Prove2MeRestrictedBases
