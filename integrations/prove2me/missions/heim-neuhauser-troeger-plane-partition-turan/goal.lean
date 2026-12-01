import Definitions.Def_Prove2MePlanePartitionTuran

open Prove2MePlanePartitionTuran

open scoped BigOperators

theorem Prove2MePlanePartitionTuran.strict_turan (x : ℝ) (n : ℕ) (_hx : 1 ≤ x) (_hn : 12 ≤ n) :
    coefficient x (n-1)*coefficient x (n+1) < (coefficient x n)^2 := by sorry
