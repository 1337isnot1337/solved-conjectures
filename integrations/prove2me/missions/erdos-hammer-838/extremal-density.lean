import Definitions.Def_Prove2MeErdosHammerConvexDensities

open Prove2MeErdosHammerConvexDensities

open scoped BigOperators

theorem Prove2MeErdosHammerConvexDensities.extremal_density :
    (∀ k : ℕ, 3 ≤ k → Filter.Tendsto (extremal k) Filter.atTop (nhds (limitingDensity k))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      limitingDensity k ≤ (2 : ℝ)^(-((1/2-ε)*(k : ℝ)^2)) := by sorry
