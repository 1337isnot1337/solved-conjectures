import Definitions.Def_Prove2MePoissonOrders

open Filter
open scoped Classical Topology

open Prove2MePoissonOrders

theorem Prove2MePoissonOrders.finite_order_gaps :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      (∃ γ : ℕ → ℝ, poisson γ k ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        γ (n+1) - γ n ≤ (k : ℝ)/2 + C * Real.sqrt (k * Real.log k)) ∧
      (∀ γ : ℕ → ℝ, poisson γ k → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ,
        N ≤ n ∧ (↑((k+1)/2) : ℝ) - ε < γ (n+1) - γ n) := by sorry
