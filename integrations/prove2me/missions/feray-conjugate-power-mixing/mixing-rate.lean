import Definitions.Def_Prove2MeConjugatePower

open Prove2MeConjugatePower

open scoped BigOperators

theorem Prove2MeConjugatePower.sharp_rate :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 := by sorry
