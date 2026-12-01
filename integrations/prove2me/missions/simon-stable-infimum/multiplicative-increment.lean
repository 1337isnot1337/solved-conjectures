import Definitions.Def_Prove2MeSimonStableInfimum

open Prove2MeSimonStableInfimum

open scoped BigOperators

theorem Prove2MeSimonStableInfimum.multiplicative_increment (β α : ℝ) (_hβ : 1/2 ≤ β) (_hβα : β < α) (_hα : α < 1)
    (μ βLaw : MeasureTheory.Measure ℝ) (_hμ : Stable α μ) (_hβLaw : Stable β βLaw) :
    ∃ ρ : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure ρ ∧
      ρ (Set.Ioi 0)=1 ∧ MeasureTheory.Integrable (fun r : ℝ => r) ρ ∧
      (∫ r : ℝ, r ∂ρ)=1 ∧
      normalized α μ = ((normalized β βLaw).prod ρ).map (fun p : ℝ×ℝ => p.1*p.2) := by sorry
