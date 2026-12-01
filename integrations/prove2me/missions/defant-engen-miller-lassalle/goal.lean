import Definitions.Def_Prove2MeLassalleStrictLogConcavity

open Prove2MeLassalleStrictLogConcavity

open scoped BigOperators

theorem Prove2MeLassalleStrictLogConcavity.strict_log_concavity (k j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 2*k) :
    row k (j-1) * row k (j+1) < (row k j)^2 := by sorry
