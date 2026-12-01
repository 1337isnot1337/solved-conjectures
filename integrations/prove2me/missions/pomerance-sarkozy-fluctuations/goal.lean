import Definitions.Def_Prove2MePrimeFactorFluctuations

open Prove2MePrimeFactorFluctuations

open scoped BigOperators

theorem Prove2MePrimeFactorFluctuations.quarter_root_gaussian (t : ℝ) :
    Filter.Tendsto (fun X : ℕ => proportion X {n | quarterRoot n ≤ t})
      Filter.atTop (nhds (gaussianCDF t)) := by sorry
