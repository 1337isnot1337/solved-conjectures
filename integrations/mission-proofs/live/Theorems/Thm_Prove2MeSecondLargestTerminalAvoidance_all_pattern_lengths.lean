-- Statement interface from Prove2Me. This file contains a placeholder.
-- Separate accepted proof and source credit at https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#imported-statements
-- https://prove2.me/theorems/9d96d096-224c-53ef-b99d-fba93fe36388?view=graph by @cinna-davis (Apache-2.0).
import Definitions.Def_Prove2MeSecondLargestTerminalAvoidance

open Prove2MeSecondLargestTerminalAvoidance

open scoped BigOperators

theorem Prove2MeSecondLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) (d+1) : ℝ) /
      (((n : ℝ)*increasingAvoidance n d)/((d : ℝ)*((d : ℝ)-1))))
      Filter.atTop (nhds 1) := by sorry
