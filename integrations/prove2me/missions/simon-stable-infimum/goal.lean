import Definitions.Def_Prove2MeSimonStableInfimum

open Prove2MeSimonStableInfimum

open scoped BigOperators

theorem Prove2MeSimonStableInfimum.convex_order (β α : ℝ) (_hβ : 1/2 ≤ β) (_hβα : β < α) (_hα : α < 1)
    (μ βLaw : MeasureTheory.Measure ℝ) (_hμ : Stable α μ) (_hβLaw : Stable β βLaw) :
    ConvexOrder (normalized β βLaw) (normalized α μ) := by sorry
