import Mathlib

namespace Prove2MeDisjointSquareBlocks

def block (length a : ℕ) : Finset ℕ := Finset.Icc (a + 1) (a + length)

def blockProduct (length a : ℕ) : ℕ := ∏ v ∈ block length a, v

def DisjointBlocks (length : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (block length a) (block length b)

end Prove2MeDisjointSquareBlocks
