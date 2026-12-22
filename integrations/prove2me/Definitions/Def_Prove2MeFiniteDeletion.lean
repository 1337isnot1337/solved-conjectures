import Mathlib

namespace Prove2MeFiniteDeletion

def sidon (A : Set ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
    x + y = u + v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def exactOrder (h : ℕ) (A : Set ℕ) : Prop :=
  (∃ N : ℕ, ∀ n ≥ N, ∃ x : Fin h ↪ ℕ, (∀ i, x i ∈ A) ∧ ∑ i, x i = n) ∧
  ∀ j : ℕ, 0 < j → j < h → ∀ M : ℕ, ∃ n ≥ M,
    ∀ x : Fin j → ℕ, (∀ i, x i ∈ A) → ∑ i, x i ≠ n

end Prove2MeFiniteDeletion
