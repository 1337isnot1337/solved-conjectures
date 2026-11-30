import Definitions.Def_Prove2MePinnedDistance

open Prove2MePinnedDistance

open scoped BigOperators

theorem Prove2MePinnedDistance.mean_gap :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card →
      (noThreeCollinear P ∨ noFourCocircular P) →
      (1 / 3 + η) * (P.card : ℝ)^2 < ∑ p ∈ P, (pinnedCount P p : ℝ) := by sorry
