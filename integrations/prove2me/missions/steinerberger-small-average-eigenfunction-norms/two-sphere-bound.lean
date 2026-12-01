import Definitions.Def_Prove2MeSteinerbergerSmallAverageNorm

open Prove2MeSteinerbergerSmallAverageNorm

open scoped BigOperators

theorem Prove2MeSteinerbergerSmallAverageNorm.two_sphere_bound :
    (∃ degree : ℕ → ℕ, ∃ b : ℕ → Poly 2, OrderedEigenbasis degree b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        cumulative b N ≤ C*(N : ℝ)^((7 : ℝ)/8)) ∧
    (∀ degree : ℕ → ℕ, ∀ b : ℕ → Poly 2, OrderedEigenbasis degree b →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
        c*(N : ℝ)^((7 : ℝ)/8) ≤ cumulative b N) := by sorry
