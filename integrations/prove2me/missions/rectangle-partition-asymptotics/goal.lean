import Definitions.Def_Prove2MeGrowingRectanglePartitions

open Prove2MeGrowingRectanglePartitions

open scoped BigOperators

theorem Prove2MeGrowingRectanglePartitions.uniform_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 2 ≤ H ∧ ∀ h w : ℕ, H ≤ h → h ≤ w →
      |Real.log (rectangleCount h w : ℝ) / scale h w -
        Real.pi*Real.sqrt (2/3)| < ε := by sorry
