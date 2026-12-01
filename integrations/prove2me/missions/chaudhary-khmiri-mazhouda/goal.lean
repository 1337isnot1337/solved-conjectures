import Definitions.Def_Prove2MeChaudharyKhmiriMazhouda

open Prove2MeChaudharyKhmiriMazhouda

open scoped BigOperators

theorem Prove2MeChaudharyKhmiriMazhouda.li_difference :
    ∃ L : ℝ, L < -(3 : ℝ)/2 ∧
      Filter.Tendsto (fun T : ℝ => (liCutoff 2 T-liCutoff 1 T).re)
        Filter.atTop (nhds L) := by sorry
