import Definitions.Def_Prove2MeLiang03102

open Prove2MeLiang03102

open scoped BigOperators

theorem Prove2MeLiang03102.exact_periods :
    IsLeast {p | 0 < p ∧ DiagonalPeriod p} 4 ∧
    IsLeast {p | 0 < p ∧ EdgePeriod p} 5 := by sorry
