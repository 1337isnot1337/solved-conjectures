import Definitions.Def_Prove2MeBatistaEgyptian

open Prove2MeBatistaEgyptian

open scoped BigOperators

theorem Prove2MeBatistaEgyptian.batista_congruence (k : ℕ) (_hk : 0 < k) (_hmod : k % 5 ≠ 1) (_hs : ∃ t, Solution k t) :
    ∃ best, Solution k best ∧
      (∀ t, Solution k t → best = t ∨ LexLess best t) ∧
      (∀ t, Solution k t → t ≠ best → t.2.2 < best.2.2) := by sorry
