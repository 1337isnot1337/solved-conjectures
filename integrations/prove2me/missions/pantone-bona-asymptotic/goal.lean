import Definitions.Def_Prove2MeLargestTerminalAvoidance

open Prove2MeLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeLargestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 5 : ℝ) /
      scale (625*Real.sqrt 3/(192*Real.pi)) 10 4 n) Filter.atTop (nhds 1) := by sorry
