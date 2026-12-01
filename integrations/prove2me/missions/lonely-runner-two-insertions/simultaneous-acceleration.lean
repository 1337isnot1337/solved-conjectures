import Definitions.Def_Prove2MeTwoLonelyRunnerInsertions

open Prove2MeTwoLonelyRunnerInsertions

open scoped BigOperators

theorem Prove2MeTwoLonelyRunnerInsertions.simultaneous_acceleration (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c)
    (m : Fin (p-1) → ℕ) (hm : ValidAcceleration p m) :
    ∃ t ∈ window p, delay p ≤ phaseDistance ((b : ℝ)*t) ∧
      delay p ≤ phaseDistance ((c : ℝ)*t) ∧
      ∀ i, delay p ≤ phaseDistance (((i.val+1)*m i : ℕ)*t) := by sorry
