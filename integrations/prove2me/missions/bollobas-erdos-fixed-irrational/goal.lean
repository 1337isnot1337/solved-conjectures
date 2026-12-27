import Definitions.Def_Prove2MeBollobasErdosFixedIrrational

open Prove2MeBollobasErdosFixedIrrational

theorem Prove2MeBollobasErdosFixedIrrational.codegree_deviations_and_short_paths :
    (∀ α d c : ℝ, Irrational α → 0 < d → d < 1 → 1 < c →
      0 < halfPeriodBias d ∧
      ∀ η : ℝ, 0 < η →
        (HasArbitrarilyLargePairs c fun _ p i j =>
          AllThreeRatesSatisfy α d p i j fun x => x < d ^ 2 - 2 * halfPeriodBias d / 5 + η) ∧
        (HasArbitrarilyLargePairs c fun _ p i j =>
          AllThreeRatesSatisfy α d p i j fun x => d ^ 2 + 2 * halfPeriodBias d / 5 - η < x)) ∧
    ∀ c : ℝ, 1 < c → c < (3 + Real.sqrt 5) / 2 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ 1 / Real.sqrt c + ε₀ < 1 ∧
      ∀ α : ℝ, Irrational α →
        HasArbitrarilyLargePairs c fun k p i j =>
          ∀ d : ℝ, d ≤ 1 / Real.sqrt c + ε₀ → shortPaths α d p i j < k := by sorry
