import Definitions.Def_Prove2MeMisereDominationGame

open Prove2MeMisereDominationGame

open scoped BigOperators

theorem Prove2MeMisereDominationGame.path_outcome (n : ℕ) (hn : 1 ≤ n) :
    (¬ wins n (pathEdge n) ∅) ↔ n=1 ∨ n=5 ∨ n%4=2 := by sorry
