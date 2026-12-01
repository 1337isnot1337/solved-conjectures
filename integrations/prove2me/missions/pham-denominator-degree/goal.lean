import Definitions.Def_Prove2MePhamDenominator

open Prove2MePhamDenominator

open scoped BigOperators

theorem Prove2MePhamDenominator.exact_counterexample :
    word.length = 10 ∧ RotationsDistinct word ∧
    ∃ H : PowerSeries ℚ, OrbitLevelLimit word H ∧
      (denominator : PowerSeries ℚ)*H=(numerator : PowerSeries ℚ) ∧
      IsCoprime denominator numerator ∧ denominator.natDegree=5 ∧
      ∀ A B : Polynomial ℚ, (B : PowerSeries ℚ)*H=(A : PowerSeries ℚ) →
        B ≠ 0 → 5 ≤ B.natDegree := by sorry
