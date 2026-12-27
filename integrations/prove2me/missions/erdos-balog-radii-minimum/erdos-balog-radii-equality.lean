import Definitions.Def_Prove2MeErdosBalog

open Filter Prove2MeErdosBalog

theorem Prove2MeErdosBalog.eventual_radii_equality :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      (IsAdmissible P ∧ (radii P).Finite ∧ (radii P).ncard = minimumCount (n - 1) ↔
        ∃ N : ℕ, IsOptimalOrder (n - 1) N ∧ IsCenteredSelection P N) := by sorry
