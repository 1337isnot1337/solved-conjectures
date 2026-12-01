import Definitions.Def_Prove2MeLineSizeAsymptotic

open Prove2MeLineSizeAsymptotic

open scoped BigOperators

theorem Prove2MeLineSizeAsymptotic.sharp_asymptotic :
    Filter.Tendsto (fun n : ℕ => (profileCount n : ℝ) / asymptoticMain n)
      Filter.atTop (nhds 1) := by sorry
