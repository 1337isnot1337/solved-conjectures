import Definitions.Def_Prove2MeCantorExponents

open Prove2MeCantorExponents

theorem Prove2MeCantorExponents.quadratic_gap : Real.log 2 / Real.log 3 / 1224 ≤
    (dimH {x : ℝ | CantorPoint x ∧
      IsLUB (SmallValues x 1) 100 ∧ IsLUB (CloseRoots x 1) 100 ∧
      IsLUB (SmallValues x 2) (203 / 2) ∧ IsLUB (CloseRoots x 2) 101}).toReal := by sorry
