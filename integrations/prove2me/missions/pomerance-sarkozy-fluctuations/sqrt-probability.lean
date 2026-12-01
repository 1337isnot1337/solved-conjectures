import Definitions.Def_Prove2MePrimeFactorFluctuations

open Prove2MePrimeFactorFluctuations

open scoped BigOperators

theorem Prove2MePrimeFactorFluctuations.sqrt_probability (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ => proportion X {n | ε < |sqrtScaled n|})
      Filter.atTop (nhds 0) := by sorry
