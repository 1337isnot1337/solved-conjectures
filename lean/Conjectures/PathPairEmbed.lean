import Conjectures.PathPairDefs

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

theorem Routes.of_walks (p : ∀ i, G.Walk (x i) (y i))
    (dis : ∀ i j, i ≠ j → ∀ e, e ∈ (p i).edges → e ∉ (p j).edges) :
    Routes G x y :=
  ⟨fun i => (p i).bypass, fun i => (p i).bypass_isPath, fun i j h e u v =>
    dis i j h e ((p i).edges_bypass_subset_edges u) ((p j).edges_bypass_subset_edges v)⟩

theorem Routes.embed (rt : Routes G x y) (f : V ↪ W) :
    Routes (G.map f) (f ∘ x) (f ∘ y) := by
  obtain ⟨p,_,dis⟩ := rt
  let h : G →g G.map f := ⟨f,fun hu => map_adj_apply.mpr hu⟩
  refine Routes.of_walks (fun i => (p i).map h) ?_
  intro i j ne e hi hj
  rw [Walk.edges_map,List.mem_map] at hi hj
  obtain ⟨u,pu,rfl⟩ := hi
  obtain ⟨v,pv,eq⟩ := hj
  have same : v = u := Sym2.map.injective f.injective eq
  exact dis i j ne u pu (same ▸ pv)

variable [Fintype V] [Fintype W]

theorem max_map (G : SimpleGraph V) (f : V ↪ W) :
    (G.map f).maxDegree ≤ G.maxDegree := by
  apply maxDegree_le_of_forall_degree_le
  intro v
  by_cases hv : v ∈ (G.map f).support
  · rw [support_map] at hv
    obtain ⟨u,_,rfl⟩ := hv
    rw [degree_map_apply]
    exact G.degree_le_maxDegree u
  rw [(degree_eq_zero_iff_notMem_support _ _).mpr hv]
  exact Nat.zero_le _

theorem deg_union (G H : SimpleGraph V) :
    (G ⊔ H).maxDegree ≤ G.maxDegree + H.maxDegree := by
  apply maxDegree_le_of_forall_degree_le
  intro v
  rw [← card_neighborFinset_eq_degree,neighborFinset_sup]
  refine (card_union_le _ _).trans ?_
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
  exact Nat.add_le_add (G.degree_le_maxDegree v) (H.degree_le_maxDegree v)

end
end PathPair
