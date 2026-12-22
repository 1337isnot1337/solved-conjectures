import Mathlib

open Equiv Function Relation

namespace Prove2MeDoubleTorusMinimum

noncomputable def cycles {n : ℕ} (p : Perm (Fin n)) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid p))

def triangulation {n : ℕ} (σ α : Perm (Fin n)) : Prop :=
  (∀ d, α (α d) = d ∧ α d ≠ d) ∧
  (∀ d e, ReflTransGen (fun x y => y = σ x ∨ y = α x) d e) ∧
  (∀ d, minimalPeriod (σ * α) d = 3) ∧
  (∀ d, ¬ σ.SameCycle d (α d)) ∧
  (∀ d, Even (minimalPeriod σ d)) ∧
  (cycles σ : ℤ) - cycles α + cycles (σ * α) = -2

def colorable {n : ℕ} (σ α : Perm (Fin n)) : Prop :=
  ∃ c : Fin n → Fin 3, (∀ d, c (α d) = c d) ∧
    ∀ d k, ∃ j : ℕ, c (((σ * α) ^ j) d) = k

end Prove2MeDoubleTorusMinimum
