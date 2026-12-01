import Definitions.Def_Prove2MeShutoutBreakerStrategy

open Prove2MeShutoutBreakerStrategy

open scoped BigOperators

theorem Prove2MeShutoutBreakerStrategy.exponential_degree_bound (n s : ℕ) (hs : 0 < s) (G : SimpleGraph (Fin n)) :
    (maxDegree G : ℝ) < (2:ℝ)^s/8 → BreakerWins G s := by sorry
