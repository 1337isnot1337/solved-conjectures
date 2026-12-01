import Definitions.Def_Prove2MeLargestTerminalAvoidance

open Prove2MeLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) (d+2) : ℝ) / extendedScale d n)
      Filter.atTop (nhds 1) := by sorry
