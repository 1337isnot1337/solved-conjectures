import Definitions.Def_Prove2MeThirdLargestTerminalAvoidance

open Prove2MeThirdLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeThirdLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 3 : ℝ) /
      scale (9*Real.sqrt 3/(16*Real.pi)) 9 3 n) Filter.atTop (nhds 1) := by sorry
