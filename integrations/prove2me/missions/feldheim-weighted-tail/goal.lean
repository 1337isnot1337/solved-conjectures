import Definitions.Def_Prove2MeFeldheimWeightedTail

open Prove2MeFeldheimWeightedTail

open scoped BigOperators

theorem Prove2MeFeldheimWeightedTail.unbounded_weighted_tail_ratio (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hu : ∀ x : ℝ, 0 < μ (Set.Ioi x)) (hv : ∀ x : ℝ, 0 < ν (Set.Ioi x))
    (weight : ℝ) (hweight_pos : 0 < weight) (hweight_lt : weight < 1) (C M : ℝ) (hC : 0 < C) :
    ∃ t ≥ M, C * tail μ t * tail ν t < weightedTail μ ν weight t := by sorry
