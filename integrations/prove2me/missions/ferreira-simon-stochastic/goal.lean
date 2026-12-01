import Definitions.Def_Prove2MeMittagLefflerOrder

open Prove2MeMittagLefflerOrder

open scoped BigOperators

theorem Prove2MeMittagLefflerOrder.stochastic_monotonicity (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : StableLaw a μ) (hν : StableLaw b ν) (z : ℝ) :
    scaledTail b ν z ≤ scaledTail a μ z := by sorry
