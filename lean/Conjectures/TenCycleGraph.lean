import Conjectures.TenCycleEdges
import Conjectures.TenCycleThin

/-! Bipartite hosts of exact size obtained from the sampled line system. -/

namespace DukeErdosRodlTenCycles.Sample

open SimpleGraph

theorem thin {P Λ : Type*} [Fintype Λ] {pts : Λ → Finset P} {r : ℕ}
    (h : LineHyp pts r) (c m : ℕ) (hm : m ≤ Fintype.card Λ * (r*c)) :
    ∃ G : SimpleGraph (Λ ⊕ (P × Fin c)), G ≤ incGraph pts c ∧
      G.edgeSet.ncard = m ∧ G.Colorable 2 := by
  obtain ⟨G, le, size⟩ := thin_edges (incGraph pts c) m (hm.trans (inc_edges h c).ge)
  exact ⟨G, le, size, Colorable.mono_left le (inc_bipartite pts c)⟩

end DukeErdosRodlTenCycles.Sample
