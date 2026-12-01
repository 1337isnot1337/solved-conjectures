import Definitions.Def_Prove2MeBursteinA218225

open Prove2MeBursteinA218225

open scoped BigOperators

theorem Prove2MeBursteinA218225.equal_counts_and_cubic :
    (∀ n, countX n=countY n) ∧ Cubic (nonemptySeries countX) ∧
      (∀ F : PowerSeries ℤ, Cubic F → F=nonemptySeries countX) := by sorry
