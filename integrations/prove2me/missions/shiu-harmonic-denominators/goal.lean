import Definitions.Def_Prove2MeShiuDenominators

theorem Prove2MeShiuDenominators.no_two_sided_estimate :
    ¬ ∃ c C X : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, X < x →
      c * x / Real.log x < (Prove2MeShiuDenominators.count x : ℝ) ∧
      (Prove2MeShiuDenominators.count x : ℝ) < C * x / Real.log x := by sorry
