import Definitions.Def_Prove2MeLiTinyGrowth

open Prove2MeLiTinyGrowth

open scoped BigOperators

theorem Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio :
    ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
      C * (n : ℝ)^((1 : ℝ)/4) < ‖tiny n‖ := by sorry
