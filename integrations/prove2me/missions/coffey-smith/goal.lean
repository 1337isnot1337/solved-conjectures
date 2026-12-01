import Definitions.Def_Prove2MeCoffeySmith

open Prove2MeCoffeySmith

open scoped BigOperators

theorem Prove2MeCoffeySmith.named_conjecture_false :
    ¬ ∀ ε : ℝ, 0 < ε →
      Upper ε ∧ PositiveFraction (positiveLarge ε) ∧ PositiveFraction (negativeLarge ε) := by sorry
