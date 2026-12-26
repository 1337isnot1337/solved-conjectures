import Definitions.Def_Prove2MeErdosBalog

open Filter Prove2MeErdosBalog

theorem Prove2MeErdosBalog.eventual_radii_minimum :
    ∀ᶠ n : ℕ in atTop,
      (∀ P : Finset ℂ, P.card = n → IsAdmissible P →
        (radii P).Finite ∧ minimumCount (n - 1) ≤ (radii P).ncard) ∧
      ∃ P : Finset ℂ, P.card = n ∧ IsAdmissible P ∧
        (radii P).Finite ∧ (radii P).ncard = minimumCount (n - 1) := by sorry
