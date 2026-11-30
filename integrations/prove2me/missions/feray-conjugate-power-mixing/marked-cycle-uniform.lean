import Definitions.Def_Prove2MeConjugatePower

open Prove2MeConjugatePower
open scoped BigOperators

theorem Prove2MeConjugatePower.marked_cycle_uniform (x : ℝ) :
    Filter.Tendsto (fun n => markedCycleCDF n x) Filter.atTop (nhds (min 1 (max 0 x))) := by sorry
