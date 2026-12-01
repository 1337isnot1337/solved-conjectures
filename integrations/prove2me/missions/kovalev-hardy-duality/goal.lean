import Definitions.Def_Prove2MeKovalevHardyDuality

open Prove2MeKovalevHardyDuality

open scoped BigOperators

theorem Prove2MeKovalevHardyDuality.uniform_diagonal_violation (n : ℕ) (_hn : 500001 ≤ n) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧
      dualHone (Matrix.diagonal a) < sourceConstant n * hardy 4 (Matrix.diagonal a) := by sorry
