import Conjectures.DukeErdosRodlTenCycles

/-! Edge deletion preserving the vertex type. -/

namespace DukeErdosRodlTenCycles.Sample

open SimpleGraph

/-- Retain any prescribed number of edges up to the size of the host. -/
theorem thin_edges {V : Type*} (G : SimpleGraph V) (m : ℕ) (hm : m ≤ G.edgeSet.ncard) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.ncard = m := by
  obtain ⟨E, sub, size⟩ := Set.exists_subset_card_eq hm
  have eq : (fromEdgeSet E).edgeSet = E := by
    rw [edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm (fun _ he => he.1) (fun _ he =>
      ⟨he, G.edgeSet_subset_compl_diagSet (sub he)⟩)
  refine ⟨fromEdgeSet E, edgeSet_subset_edgeSet.mp ?_, by rw [eq, size]⟩
  rw [eq]
  exact sub

end DukeErdosRodlTenCycles.Sample
