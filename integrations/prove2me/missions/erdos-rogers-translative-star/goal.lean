import Definitions.Def_Prove2MeTranslativeStar

open Prove2MeTranslativeStar

theorem Prove2MeTranslativeStar.star_lower_bound :
    ∀ d : ℕ, 1 ≤ d → d ≤ 5 →
      ∀ K X : Set (Space d), IsTranslativeTiling K X →
        ∀ x ∈ X, (starVectors K X x).encard ≥ (2 ^ (d + 1) - 1 : ℕ) := by sorry
