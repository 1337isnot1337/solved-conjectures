import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeTriangularPairs

def quadruple (n : ℕ) (s : Finset ℕ) : Prop :=
  s.card = 4 ∧ (∀ a ∈ s, 0 < a) ∧
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ r : ℕ, 2*(a*b+n) = r*(r+1)

end Prove2MeTriangularPairs
