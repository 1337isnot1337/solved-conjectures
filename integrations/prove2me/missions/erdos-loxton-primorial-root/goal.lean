import Definitions.Def_Prove2MeErdosLoxton

open Prove2MeErdosLoxton

theorem Prove2MeErdosLoxton.primorial_root_asymptotic :
    Filter.Tendsto (fun h : ℕ =>
      (chainSumCount (firstPrimeProduct h) : ℝ) ^ (1 / (h : ℝ)) /
        ((h : ℝ) / (Real.exp 1 * Real.log 2)))
      Filter.atTop (nhds 1) := by sorry
