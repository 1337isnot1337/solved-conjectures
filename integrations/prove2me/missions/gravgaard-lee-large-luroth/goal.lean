import Definitions.Def_Prove2MeLargeLurothSum

open Prove2MeLargeLurothSum

open scoped BigOperators

theorem Prove2MeLargeLurothSum.positive_interval (k : ℕ) (hk : 2 ≤ k) :
    Set.Ioc 0 (1 / ((k : ℝ) - 1)) ⊆ setSum (lowerDigitSet k) (lowerDigitSet k) := by sorry
