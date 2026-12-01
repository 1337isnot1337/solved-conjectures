import Definitions.Def_Prove2MeThirdLargestTerminalAvoidance

open Prove2MeThirdLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeThirdLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 3 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) d : ℝ) /
      (((n : ℝ)*increasingAvoidance n d)/((d : ℝ)^2)))
      Filter.atTop (nhds 1) := by sorry
