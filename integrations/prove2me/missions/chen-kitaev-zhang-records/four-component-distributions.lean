import Definitions.Def_Prove2MeCKZRecordDistributions

open Prove2MeCKZRecordDistributions

open scoped BigOperators

theorem Prove2MeCKZRecordDistributions.four_component_distributions (n j : ℕ) (_hn : 0 < n) (_hj : 1 ≤ j) :
    count n .rightMax .reducible (j+1) ≤ count n .rightMax .reducible j ∧
    count n .leftMin .reducible (j+1) ≤ count n .leftMin .reducible j ∧
    count n .leftMax .irreducible (j+1) ≤ count n .leftMax .irreducible j ∧
    count n .rightMin .irreducible (j+1) ≤ count n .rightMin .irreducible j := by sorry
