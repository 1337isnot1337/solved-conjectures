import Mathlib

namespace Prove2MeTournamentDominationConnectivity

def Tournament {n : ℕ} (A : Fin n → Fin n → Prop) : Prop :=
  (∀ x, ¬ A x x) ∧ ∀ x y, x ≠ y → (A x y ↔ ¬ A y x)

def Dominating {n : ℕ} (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  ∀ x : Fin n, x ∉ S → ∃ y ∈ S, A y x

def MinimalDominating {n : ℕ} (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  Dominating A S ∧ ∀ T : Finset (Fin n), T ⊆ S → T ≠ S → ¬ Dominating A T

def CoOccur {n : ℕ} (A : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  ∃ S : Finset (Fin n), MinimalDominating A S ∧ x ∈ S ∧ y ∈ S

end Prove2MeTournamentDominationConnectivity
