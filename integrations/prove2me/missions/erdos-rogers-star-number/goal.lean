import Definitions.Def_Prove2MeErdosRogersStarNumber

open Prove2MeErdosRogersStarNumber

theorem Prove2MeErdosRogersStarNumber.tiling_star_bounds :
    (∀ n : ℕ, 6 ≤ n → HasTilingWithStarAtMost n (124 * 2 ^ (n - 6) - 1)) ∧
    (∀ r t : ℕ, 1 ≤ r → t < 8 →
      ∃ k : ℕ, HasTilingWithStarAtMost (8 * r + t) k ∧
        12 * (k + 1) ≤ 169 * 2 ^ t * 204 ^ r) := by sorry
