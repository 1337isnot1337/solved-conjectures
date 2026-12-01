import Definitions.Def_Prove2MeFiscusGridGame

open Prove2MeFiscusGridGame

open scoped BigOperators

theorem Prove2MeFiscusGridGame.counterexample_and_openings :
    Wins 14 ∅ ∧ ∀ v : Vertex, OpeningWins v ↔ (v.2.val=1 ∨ v.2.val=5) := by sorry
