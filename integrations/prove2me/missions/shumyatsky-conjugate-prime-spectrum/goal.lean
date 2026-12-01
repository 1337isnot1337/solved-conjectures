import Mathlib

open scoped BigOperators

theorem Prove2MeConjugatePrimeSpectrum.full_spectrum (G : Type*) [Group G] [Finite G] :
    ∃ a b : G, IsConj a b ∧ ∀ p : ℕ, p.Prime →
      (p ∣ Nat.card (Subgroup.closure ({a, b} : Set G)) ↔ p ∣ Nat.card G) := by sorry
