import Definitions.Def_Prove2MeLiang03123

open Prove2MeLiang03123

open scoped BigOperators

theorem Prove2MeLiang03123.exact_normalization (a b m d : ℕ) (hab : a ≤ b) (hb : b ≤ 2) :
    winning [a,b,m,m+d] ↔
      winning [a,b,normalize 19 m,normalize 19 m+normalize 6 d] := by sorry
