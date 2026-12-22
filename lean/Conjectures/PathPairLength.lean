import Conjectures.PathPairDefs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Edge-disjoint paths use at most the edge budget supplied by the
maximum degree. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}

theorem path_budget {x y : I → V} (p : ∀ i, G.Walk (x i) (y i))
    (path : ∀ i, (p i).IsPath)
    (dis : ∀ i j, i ≠ j → ∀ e, e ∈ (p i).edges → e ∉ (p j).edges) :
    ∑ i, (p i).length ≤ G.edgeFinset.card := by
  let t := fun i => (p i).edges.toFinset
  have distinct : ((univ : Finset I) : Set I).PairwiseDisjoint t := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun e hi hj =>
      dis i j ne e (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  have sub : univ.biUnion t ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact mem_edgeFinset.mpr ((p i).edges_subset_edgeSet (List.mem_toFinset.mp hi))
  have len (i : I) : (p i).length = (t i).card := by
    simp only [t,List.toFinset_card_of_nodup (path i).isTrail.edges_nodup,Walk.length_edges]
  simp_rw [len]
  rw [← card_biUnion distinct]
  exact card_le_card sub

theorem edge_budget (G : SimpleGraph V) :
    2*G.edgeFinset.card ≤ Fintype.card V * G.maxDegree := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simpa using sum_le_sum (s:=univ) (fun x _ => G.degree_le_maxDegree x)

end
end PathPair
