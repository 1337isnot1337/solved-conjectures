import Definitions.Def_Prove2MeCutArithmeticPeriodicity

open Prove2MeCutArithmeticPeriodicity

open scoped BigOperators

theorem Prove2MeCutArithmeticPeriodicity.optimal_period :
    ArithmeticFrom sequence 7 12 8 ∧
    (∀ start p s : ℕ, 0 < p → ArithmeticFrom sequence start p s → 12 ≤ p) ∧
    (∀ start s : ℕ, 1 ≤ start → ArithmeticFrom sequence start 12 s → 7 ≤ start ∧ s=8) := by sorry
