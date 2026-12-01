import Definitions.Def_Prove2MeUpperLowerLurothInterval

open Prove2MeUpperLowerLurothInterval

open scoped BigOperators

theorem Prove2MeUpperLowerLurothInterval.exact_interval (k : ℕ) (hk : 2 ≤ k) :
    setSum (upperDigitSet k) (lowerDigitSet k) = Set.Ioc (diameter k) (1 + diameter k) := by sorry
