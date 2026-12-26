import Definitions.Def_Prove2MeErdosReveszFavourites

open Prove2MeErdosReveszFavourites

theorem Prove2MeErdosReveszFavourites.eventual_polylog_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ᵐ ω ∂fairBits, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        (distinctCount ω n : ℝ) < (Real.log (n : ℝ)) ^ c := by sorry
