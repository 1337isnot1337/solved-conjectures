import Conjectures.ABSSProbMean

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V Ω : Type} [DecidableEq V] [Fintype Ω]

/-- Sampling law for an array indexed by X. Interchanging two entries in
the array is realized by a weight-preserving permutation of the outcomes. -/
structure Exchange (X : Finset V) (p : Ω → ℝ) (F : Ω → V → ℝ) : Prop where
  nn : ∀ ω, 0 ≤ p ω
  one : ∑ ω, p ω = 1
  act : ∀ x ∈ X, ∀ y ∈ X, ∃ e : Equiv.Perm Ω,
    (∀ ω, p (e ω) = p ω) ∧ ∀ ω, p ω ≠ 0 → ∀ z ∈ X, F (e ω) z = F ω (Equiv.swap x y z)

variable [Fintype V]

structure Matching (X I : Finset V) (p : (V → V) → ℝ) : Prop where
  nn : ∀ f, 0 ≤ p f
  one : ∑ f, p f = 1
  bij : ∀ f, p f ≠ 0 → Set.BijOn f ↑X ↑I
  swap : ∀ x ∈ X, ∀ y ∈ X, ∀ f, p (f ∘ Equiv.swap x y) = p f

def uniform {I : Type} [Fintype I] (_ : I) : ℝ := (Fintype.card I : ℝ)⁻¹

end
end ABSS.Draw
