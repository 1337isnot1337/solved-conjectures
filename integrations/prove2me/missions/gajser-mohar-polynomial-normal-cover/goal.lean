import Definitions.Def_Prove2MeNormalGraphCoverOrder

open Prove2MeNormalGraphCoverOrder

open scoped BigOperators

theorem Prove2MeNormalGraphCoverOrder.sharp_polynomial_degree (c s : ℕ) (hc : 0 < c) (hs : 0 < s) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasNormalCover c s G →
      n ≤ growth c s) ∧
    (c + 1 ≤ s → ∃ (n : ℕ) (G : SimpleGraph (Fin n)), HasNormalCover c s G ∧
      growth c ((s - 1) / c + 1) ≤ n) := by sorry
