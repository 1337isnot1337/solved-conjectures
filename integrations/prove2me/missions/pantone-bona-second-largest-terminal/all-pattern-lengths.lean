import Definitions.Def_Prove2MeSecondLargestTerminalAvoidance

open Prove2MeSecondLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeSecondLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) (d+1) : ℝ) /
      (((n : ℝ)*increasingAvoidance n d)/((d : ℝ)*((d : ℝ)-1))))
      Filter.atTop (nhds 1) := by sorry
