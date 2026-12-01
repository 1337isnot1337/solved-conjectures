import Definitions.Def_Prove2MeShutoutBreakerStrategy

open Prove2MeShutoutBreakerStrategy

open scoped BigOperators

theorem Prove2MeShutoutBreakerStrategy.degree_condition (n s : ℕ) (hs : 2 ≤ s) (G : SimpleGraph (Fin n)) (hD : 1 ≤ maxDegree G) :
    2/(2:ℝ)^s ≤ degreeRatio (maxDegree G) → BreakerWins G s := by sorry
