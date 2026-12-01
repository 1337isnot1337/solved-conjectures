import Definitions.Def_Prove2MeCKZRecordDistributions

open Prove2MeCKZRecordDistributions

open scoped BigOperators

theorem Prove2MeCKZRecordDistributions.unimodal_at_two (n : ℕ) (_hn : 3 ≤ n) (stat : Record) :
    (∀ j < 2, count n stat .all j ≤ count n stat .all (j+1)) ∧
    (∀ j ≥ 2, count n stat .all (j+1) ≤ count n stat .all j) := by sorry
