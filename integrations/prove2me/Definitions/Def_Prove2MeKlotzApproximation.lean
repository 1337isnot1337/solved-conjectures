import Mathlib

namespace Prove2MeKlotzApproximation

open scoped Classical

def solutionFree {k : ℕ} (c : Fin k → ℤ) (A : Set ℕ) : Prop :=
  (∀ n ∈ A, 0 < n) ∧
    ∀ x : Fin k → ℕ, (∀ i, x i ∈ A) → (∑ i, c i * (x i : ℤ)) ≠ 0

noncomputable def harmonic (A : Set ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ A), (n : ℝ)⁻¹

noncomputable def optimum {k : ℕ} (c : Fin k → ℤ) (N : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ A, solutionFree c A ∧ harmonic A N = y}

end Prove2MeKlotzApproximation
