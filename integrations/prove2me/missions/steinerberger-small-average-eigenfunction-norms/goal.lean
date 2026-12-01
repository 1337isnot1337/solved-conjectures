import Definitions.Def_Prove2MeSteinerbergerSmallAverageNorm

open Prove2MeSteinerbergerSmallAverageNorm

open scoped BigOperators

theorem Prove2MeSteinerbergerSmallAverageNorm.optimal_cumulative_bound :
    (∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 3, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        cumulative b N ≤ C*(N : ℝ)^((5 : ℝ)/6)) ∧
    (∀ degree : ℕ → ℕ, ∀ b : ℕ → Poly 3, OrderedEigenbasis degree b →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
        c*(N : ℝ)^((5 : ℝ)/6) ≤ cumulative b N) := by sorry
