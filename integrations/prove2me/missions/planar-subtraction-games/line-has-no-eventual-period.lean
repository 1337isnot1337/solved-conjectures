import Definitions.Def_Prove2MePlanarSubtraction

open Prove2MePlanarSubtraction

open scoped BigOperators

theorem Prove2MePlanarSubtraction.line_has_no_eventual_period (N s : ℕ) (_hs : 0 < s) :
    ∃ y : ℕ, N ≤ y ∧
      ((Wins (138*y+124) y ∧ ¬ Wins (138*(y+s)+124) (y+s)) ∨
       (¬ Wins (138*y+124) y ∧ Wins (138*(y+s)+124) (y+s))) := by sorry
