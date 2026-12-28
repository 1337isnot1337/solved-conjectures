import Mathlib

namespace Prove2MeInitialSums

open scoped Classical in
def DenseIntervals (A : Set ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ u n : ℕ, 0 < u ∧ N ≤ n ∧
    δ * n ≤ (((Finset.range n).filter fun i => u+i ∈ A).card : ℝ)

end Prove2MeInitialSums
