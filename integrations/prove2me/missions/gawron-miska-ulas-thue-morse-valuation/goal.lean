import Definitions.Def_Prove2MeThueMorseValuation

open Prove2MeThueMorseValuation

open scoped BigOperators

theorem Prove2MeThueMorseValuation.unbounded_exponent_counterexamples (k : ℕ) (hk : 11 ≤ k) :
    let m := 2^k+1
    let N := 25*2^(k-3)
    coefficient m (N-1)≠0 ∧ coefficient m N≠0 ∧
    valuation (coefficient m (N-1))=11 ∧ valuation (coefficient m N)=10 := by sorry
