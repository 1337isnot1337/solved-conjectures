import Definitions.Def_Prove2MePerfectMatchingExcess

open Prove2MePerfectMatchingExcess

open scoped BigOperators

theorem Prove2MePerfectMatchingExcess.source_tail_diverges :
    ∃ c : ℕ → ℤ,
      (∀ p : ℕ, 0 < p → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (extremalEdges n p : ℤ) = (n : ℤ)^2 + c p) ∧
      (∀ p : ℕ, 2 ≤ p → lowerBound p ≤ (c p : ℝ)) ∧
      (∀ p : ℕ, 0 < p → ∃ q : ℕ, p ≤ q ∧ c q = tailMin c p) ∧
      Filter.Tendsto (tailMin c) Filter.atTop Filter.atTop := by sorry
