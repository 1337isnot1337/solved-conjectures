import Mathlib

open Filter

namespace Prove2MeIntervalDifferences

def distances (A : Finset ℕ) : Set ℕ :=
  {d | ∃ x ∈ A, ∃ y ∈ A, y < x ∧ x - y = d}

noncomputable def countSets (m : ℕ) : ℕ :=
  {S | ∃ A : Finset ℕ, A ⊆ Finset.range m ∧ distances A = S}.ncard

end Prove2MeIntervalDifferences
