import Definitions.Def_Prove2MeConvexTilingSideAverages

open Prove2MeConvexTilingSideAverages

open scoped BigOperators

theorem Prove2MeConvexTilingSideAverages.unbounded_upper_mean :
    ∃ T : Tiling 1 20, ∀ M R₀ : ℝ, 0 < R₀ →
      ∃ R : ℝ, R₀ ≤ R ∧ M < meanSides T R := by sorry
