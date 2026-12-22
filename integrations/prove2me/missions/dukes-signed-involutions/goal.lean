import Definitions.Def_Prove2MeDukesSigned

open scoped Classical
open Filter Topology

open Prove2MeDukesSigned

theorem Prove2MeDukesSigned.both_parities (n p q : ℕ) (hn : 4 ≤ n) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j + q)) := by sorry
