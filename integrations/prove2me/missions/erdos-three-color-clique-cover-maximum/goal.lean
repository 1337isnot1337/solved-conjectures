import Definitions.Def_Prove2MeErdosThreeColorCliqueCover

open Prove2MeErdosThreeColorCliqueCover

theorem Prove2MeErdosThreeColorCliqueCover.eventual_maximum :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ χ : ThreeColoring n, coverNumber χ ≤ (2 * n ^ 2) / 5 + 5) ∧
      (∃ χ : ThreeColoring n, coverNumber χ = (2 * n ^ 2) / 5 + 5) := by sorry
