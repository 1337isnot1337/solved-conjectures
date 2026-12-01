import Definitions.Def_Prove2MeCompactTwoDifferenceDensity

open Prove2MeCompactTwoDifferenceDensity

open scoped BigOperators

theorem Prove2MeCompactTwoDifferenceDensity.exact_character_formula (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.Measure.IsAddLeftInvariant μ] (a b : G) :
    motzkin μ a b = characterValue a b := by sorry
