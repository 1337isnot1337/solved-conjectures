import Mathlib

namespace Prove2MeFloorDoubling

def Dyadic (x : ℝ) : Prop := ∃ (a : ℤ) (b : ℕ), x = (a : ℝ) / (2 : ℝ)^b

def rays (α β : ℝ) : Set ℕ :=
  {m | 0 < m ∧ ∃ n : ℕ, m = ⌊(2 : ℝ)^n * α⌋₊ ∨ m = ⌊(2 : ℝ)^n * β⌋₊}

def StronglyComplete (A : Set ℕ) : Prop :=
  ∀ F : Finset ℕ, ∃ N : ℕ, ∀ m ≥ N,
    ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A ∧ x ∉ F) ∧ (∑ x ∈ S, x) = m

end Prove2MeFloorDoubling
