import Definitions.Def_Prove2MeSecondLargestTerminalAvoidance

open Prove2MeSecondLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeSecondLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 4 : ℝ) /
      scale (27*Real.sqrt 3/(32*Real.pi)) 9 3 n) Filter.atTop (nhds 1) := by sorry
