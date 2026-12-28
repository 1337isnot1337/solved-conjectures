import Definitions.Def_Prove2MeRuzsaExcess

open Prove2MeRuzsaExcess

theorem Prove2MeRuzsaExcess.second_increase (m D : ℕ) (hD : 1 ≤ D) (hm : D ≤ m) :
    ∃ M : ℕ, IsGreatest (Excess 1 2 m D) M ∧
      (D : ℝ) ^ (3/2 : ℝ) / 24 ≤ M ∧
      (M : ℝ) ≤ D * Real.sqrt ((1 + 2*(D : ℝ) + (D : ℝ)^2 / m) / 2) := by sorry
