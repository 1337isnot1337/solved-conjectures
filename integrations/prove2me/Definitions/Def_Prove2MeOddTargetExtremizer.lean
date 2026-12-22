import Mathlib

open Filter

namespace Prove2MeOddTargetExtremizer

def avoids (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ B : Finset ℕ, B ⊆ A → (∑ b ∈ B, b) ≠ t

def evens (N : ℕ) := (Finset.Icc 1 N).filter (fun x => x % 2 = 0)

end Prove2MeOddTargetExtremizer
