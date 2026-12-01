import Mathlib

namespace Prove2MeErdosHajnalSetMappingUpperBound

def Exterior {n : ℕ} (f : Finset (Fin n) → Fin n) : Prop :=
  ∀ A : Finset (Fin n), A ≠ Finset.univ → f A ∉ A

def ExteriorCovers {n : ℕ} (f : Finset (Fin n) → Fin n) (h : ℕ) : Prop :=
  ∀ Y : Finset (Fin n), Y.card=h → ∀ c : Fin n,
    ∃ A : Finset (Fin n), A ⊆ Y ∧ A ≠ Finset.univ ∧ f A=c

def Covers {n q : ℕ} (f : Finset (Fin n) → Fin q) (h : ℕ) : Prop :=
  ∀ Y : Finset (Fin n), Y.card=h → ∀ c : Fin q,
    ∃ A : Finset (Fin n), A ⊆ Y ∧ f A=c

noncomputable def log2 (x : ℝ) : ℝ := Real.log x/Real.log 2

end Prove2MeErdosHajnalSetMappingUpperBound
