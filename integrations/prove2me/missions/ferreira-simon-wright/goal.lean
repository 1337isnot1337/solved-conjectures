import Definitions.Def_Prove2MeWrightLogConcavityCounterfamily

open Prove2MeWrightLogConcavityCounterfamily

open scoped BigOperators

theorem Prove2MeWrightLogConcavityCounterfamily.boundary_and_interior :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/3 ∧ ∀ t : ℝ, 0 < t → t < e →
      MidpointFailure (1-t) 0 ∧ 0 < thresholdExpression (1-3*t) t ∧
      MidpointFailure (1-3*t) t := by sorry
