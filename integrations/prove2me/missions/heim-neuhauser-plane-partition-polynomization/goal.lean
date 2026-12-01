import Definitions.Def_Prove2MePlanePartitionRoots

open Prove2MePlanePartitionRoots

open scoped BigOperators

theorem Prove2MePlanePartitionRoots.both_parameter_ranges (x : ℝ) (n : ℕ)
    (_h : (5 < x ∧ 1 ≤ n) ∨ (1 ≤ x ∧ 6 ≤ n)) :
    root x (n+1) < root x n := by sorry
