import Definitions.Def_Prove2MeIntervalDifferences

open Filter

open Prove2MeIntervalDifferences

theorem Prove2MeIntervalDifferences.sharp_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      c * (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (countSets m : ℝ) ∧
      (countSets m : ℝ) ≤ C * (2 : ℝ) ^ ((m : ℝ) / 2) := by sorry
