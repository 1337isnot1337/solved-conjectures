import Definitions.Def_Prove2MeLyonGammaMedian

open Prove2MeLyonGammaMedian

open scoped BigOperators

theorem Prove2MeLyonGammaMedian.strict_decrease :
    (∀ a : ℝ, 0 < a → ∃! m : ℝ, Median a m) ∧
    ∀ a b ma mb : ℝ, 0 < a → a < b → Median a ma → Median b mb →
      (2 : ℝ)^(1/b)*mb-b < (2 : ℝ)^(1/a)*ma-a := by sorry
