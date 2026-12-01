import Mathlib

namespace Prove2MeMinimalExtendableDegreeCount

def Bipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ color : Fin n → Bool, ∀ x y, G.Adj x y → color x ≠ color y

def Extendable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  G.Connected ∧ 2*k+2 ≤ n ∧
  (∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k) ∧
  ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard = k →
    ∃ P : G.Subgraph, P.IsPerfectMatching ∧ M ≤ P

def MinimalExtendable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  Extendable G k ∧ ∀ e ∈ G.edgeSet, ¬ Extendable (G.deleteEdges {e}) k

noncomputable def degreeCount {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => G.degree v = d)).card

end Prove2MeMinimalExtendableDegreeCount
