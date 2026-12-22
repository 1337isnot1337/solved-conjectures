import Mathlib

namespace Prove2MeTypicalDeletion

def orderLE {G : Type*} [AddCommGroup G] (A : Set G) (h : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ h ∧
    {z : G | ¬ ∃ f : Fin k → G, (∀ i, f i ∈ A) ∧ ∑ i, f i = z}.Finite

def typical (G : Type*) [AddCommGroup G] (h b : ℕ) : Prop :=
  ∀ A : Set G, orderLE A h → {x | x ∈ A ∧ ¬ orderLE (A \ {x}) b}.Finite

end Prove2MeTypicalDeletion
