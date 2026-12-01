import Definitions.Def_Prove2MeBesselWeightLimits

open Prove2MeBesselWeightLimits

open scoped BigOperators

theorem Prove2MeBesselWeightLimits.e_negative_decreasing (z : ℕ → ℝ) (hz : PositiveZeros z) :
    (∀ i, E z i < 0) ∧ StrictAnti (E z) ∧
    Filter.Tendsto (E z) Filter.atTop (nhds (-(Real.pi^2)/6)) := by sorry
