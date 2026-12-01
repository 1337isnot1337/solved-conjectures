import Definitions.Def_Prove2MeConvexTilingSideAverages

open Prove2MeConvexTilingSideAverages

open scoped BigOperators

theorem Prove2MeConvexTilingSideAverages.lower_mean (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) :
    (∀ ε : ℝ, 0 < ε → ∀ R₀ : ℝ, 0 < R₀ →
      ∃ R : ℝ, R₀ ≤ R ∧ meanSides T R ≤ 6 + ε) ∧
    (∀ i, ((T.tiles i).extremePoints ℝ).Finite) ∧
    Set.Infinite {i : ℕ | sideCount (T.tiles i) ≤ 6} := by sorry
