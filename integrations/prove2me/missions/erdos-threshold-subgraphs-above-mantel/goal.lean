import Definitions.Def_Prove2MeErdosThresholdMantel

open Prove2MeErdosThresholdMantel

theorem Prove2MeErdosThresholdMantel.sharp_threshold_bound :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 < 4 * G.edgeSet.ncard →
      ∃ H : SimpleGraph (Fin n), IsThresholdSubgraphOf H G ∧ 2 * n < 3 * H.edgeSet.ncard) ∧
    (∀ n : ℕ, 6 ≤ n → ∃ G : SimpleGraph (Fin n),
      n ^ 2 + 4 ≤ 4 * G.edgeSet.ncard ∧
      ∀ H : SimpleGraph (Fin n), IsThresholdSubgraphOf H G →
        3 * H.edgeSet.ncard ≤ 2 * n + 26) := by sorry
