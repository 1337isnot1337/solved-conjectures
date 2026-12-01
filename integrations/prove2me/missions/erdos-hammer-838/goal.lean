import Definitions.Def_Prove2MeErdosHammerConvexDensities

open Prove2MeErdosHammerConvexDensities

open scoped BigOperators

theorem Prove2MeErdosHammerConvexDensities.binary_probability :
    (∀ k : ℕ, 2 ≤ k → Filter.Tendsto (binaryFraction k) Filter.atTop (nhds (convexProb k))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      |log2 (convexProb k)+(k : ℝ)^2/4| ≤ C*k*log2 ((k : ℝ)+1) := by sorry
