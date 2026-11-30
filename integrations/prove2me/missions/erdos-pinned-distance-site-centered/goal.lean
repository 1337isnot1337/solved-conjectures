import Definitions.Def_Prove2MeSiteCenteredDistances

open Prove2MeSiteCenteredDistances

open scoped BigOperators

theorem Prove2MeSiteCenteredDistances.max_gap :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ P : Finset Plane, N ≤ P.card →
      (∀ p ∈ P, ∀ r : ℝ, 0 < r → (P.filter (fun q => dist p q = r)).card ≤ 3) →
      ∃ p ∈ P, (1 / 3 + η) * (P.card : ℝ) < (pinnedCount P p : ℝ) := by sorry
