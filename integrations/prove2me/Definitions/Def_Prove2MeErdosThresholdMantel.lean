import Mathlib

namespace Prove2MeErdosThresholdMantel

-- Vertices omitted from a subgraph can be retained as isolates of weight zero.
def IsThresholdSubgraphOf {n : ℕ} (H G : SimpleGraph (Fin n)) : Prop :=
  H ≤ G ∧
  ∃ (w : Fin n → ℕ) (t : ℕ), ∀ S : Finset (Fin n),
    (∃ u ∈ S, ∃ v ∈ S, H.Adj u v) ↔ t < ∑ x ∈ S, w x

noncomputable def degreeSquareSum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ x : Fin n, (G.neighborSet x).ncard ^ 2

end Prove2MeErdosThresholdMantel
