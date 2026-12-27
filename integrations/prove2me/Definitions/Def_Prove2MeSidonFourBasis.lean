import Mathlib

namespace Prove2MeSidonFourBasis

def UniquePairSums (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Sums of exactly h terms, with repetitions allowed. -/
def exactSums (A : Set ℕ) (h : ℕ) : Set ℕ :=
  {n | ∃ x : Fin h → ℕ, (∀ i, x i ∈ A) ∧ ∑ i, x i = n}

def HasLeastOrder (A : Set ℕ) (h : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ ∃ N : ℕ, ∀ n ≥ N, n ∈ exactSums A k} h

def missingTriples (A : Set ℕ) : Set ℕ :=
  {n | 0 < n ∧ n ∉ exactSums A 3}

noncomputable def intervalCount (S : Set ℕ) (a b : ℝ) : ℕ :=
  Set.ncard {n : ℕ | n ∈ S ∧ a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b}

def HasCountingExponent (S : Set ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    X ^ (α - ε) ≤ (intervalCount S 0 X : ℝ) ∧
    (intervalCount S 0 X : ℝ) ≤ X ^ (α + ε)

end Prove2MeSidonFourBasis
