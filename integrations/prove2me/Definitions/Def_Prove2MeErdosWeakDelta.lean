import Mathlib

namespace Prove2MeErdosWeakDelta

def IsWeakDeltaTriple {n : ℕ} (A B C : Finset (Fin n)) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    (A ∩ B).card = (A ∩ C).card ∧ (A ∩ C).card = (B ∩ C).card

def IsAdmissible {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card = k) ∧
    ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ¬ IsWeakDeltaTriple A B C

end Prove2MeErdosWeakDelta
