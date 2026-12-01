import Definitions.Def_Prove2MeAgnosticThresholdLearning

open Prove2MeAgnosticThresholdLearning

open scoped BigOperators

theorem Prove2MeAgnosticThresholdLearning.proper_agnostic_learner (n : ℕ) (hn : 0 < n) :
    ∃ A : ProbabilityTheory.Kernel (Sample n) ℝ,
      ProbabilityTheory.IsMarkovKernel A ∧
      (∀ D : MeasureTheory.Measure Observation, MeasureTheory.IsProbabilityMeasure D →
        conditionalInformation A D ≤ 300) ∧
      ∀ z : Sample n, expectedLoss A z ≤
        sInf (Set.range (empiricalLoss z)) + 512 / Real.sqrt n := by sorry
