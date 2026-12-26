import Mathlib

namespace Prove2MeBurrErdosPerturbations

def IsIndexedSum (s : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ I : Finset ℕ, (∑ i ∈ I, s i) = m

def IsCompleteSequence (s : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → IsIndexedSum s m

def IsSubcompleteSequence (s : ℕ → ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, IsIndexedSum s (a + k * d)

def IsUpwardPerturbation (s t X : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, s n ≤ t n ∧ t n ≤ s n + X n

noncomputable def goldenRatioLimit : ℝ := (1 + Real.sqrt 5) / 2

def HasSubcompletenessObstruction (X : ℕ → ℕ) : Prop :=
  ∃ s : ℕ → ℕ, (∀ n : ℕ, 0 < s n) ∧
    Filter.Tendsto (fun n : ℕ => (s (n + 1) : ℝ) / (s n : ℝ))
      Filter.atTop (nhds goldenRatioLimit) ∧
    ∀ t : ℕ → ℕ, IsUpwardPerturbation s t X → ¬ IsSubcompleteSequence t

end Prove2MeBurrErdosPerturbations
