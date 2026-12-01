import Definitions.Def_Prove2MePlambeckSiegel03312

open Prove2MePlambeckSiegel03312

open scoped BigOperators

theorem Prove2MePlambeckSiegel03312.gap_normalization (a d e : ℕ) :
    winning (triple a d e) ↔ winning (triple (normalize 19 6 a) (normalize 15 3 d) (normalize 8 3 e)) := by sorry
