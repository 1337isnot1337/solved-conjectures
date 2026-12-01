import Definitions.Def_Prove2MeMisereDominationGame

open Prove2MeMisereDominationGame

open scoped BigOperators

theorem Prove2MeMisereDominationGame.cycle_outcome (n : ℕ) (hn : 3 ≤ n) :
    wins n (cycleEdge n) ∅ ↔ n=4 ∨ n=8 ∨ (13 ≤ n ∧ n%4=1) := by sorry
