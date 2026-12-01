import Definitions.Def_Prove2MeTwoLonelyRunnerInsertions

open Prove2MeTwoLonelyRunnerInsertions

open scoped BigOperators

theorem Prove2MeTwoLonelyRunnerInsertions.two_insertions (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c) :
    ∃ t ∈ window p, delay p ≤ phaseDistance ((b : ℝ)*t) ∧
      delay p ≤ phaseDistance ((c : ℝ)*t) := by sorry
