import Conjectures.MinimalSpanningForests.NoTree

/-!
# The free minimal spanning forest

The free minimal spanning forest of a graph with labels on the edges: every edge that has the
largest label in some cycle is deleted. It is a forest, and its law is invariant.
-/

open MeasureTheory Set
open WiredMinimalSpanningForestEnds (Labels law sub LocallyFinite)

namespace MinimalSpanningForests

variable {V : Type*} {G : SimpleGraph V}

/-- The edge `e` has the largest label in some cycle. -/
def Deleted (U : Labels G) (e : G.edgeSet) : Prop :=
  ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ e.1 ∈ c.edges ∧
    ∀ f : G.edgeSet, f.1 ∈ c.edges → U f ≤ U e

/-- The edges of the free minimal spanning forest. -/
def fmsfEdges (U : Labels G) : Set G.edgeSet := {e | ¬ Deleted U e}

/-- The free minimal spanning forest. -/
def fmsf (G : SimpleGraph V) (U : Labels G) : SimpleGraph V := sub G (fmsfEdges U)

/-- The free minimal spanning forest contains no cycle. -/
lemma fmsf_isAcyclic (U : Labels G) : (fmsf G U).IsAcyclic := by
  classical
  intro x c hc
  have hle : fmsf G U ≤ G := WiredMinimalSpanningForestEnds.sub_le _
  have hmem : ∀ e ∈ c.edges, e ∈ G.edgeSet := fun e he ↦
    SimpleGraph.edgeSet_mono hle (c.edges_subset_edgeSet he)
  have hne : c.edges.toFinset.attach.Nonempty := by
    rw [Finset.attach_nonempty_iff, List.toFinset_nonempty_iff]
    intro h
    exact hc.not_nil (SimpleGraph.Walk.edges_eq_nil.1 h)
  obtain ⟨⟨e, he⟩, -, hmax⟩ := Finset.exists_max_image _ (fun e : {e // e ∈ c.edges.toFinset} ↦
    U ⟨e.1, hmem _ (List.mem_toFinset.1 e.2)⟩) hne
  have he' := List.mem_toFinset.1 he
  obtain ⟨h1, h2⟩ := WiredMinimalSpanningForestEnds.mem_edgeSet_sub.1 (c.edges_subset_edgeSet he')
  refine h2 ⟨x, c.mapLe hle, hc.mapLe hle, ?_, fun f hf ↦ ?_⟩
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges]; exact he'
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hf
    exact hmax ⟨f.1, List.mem_toFinset.2 hf⟩ (Finset.mem_attach _ _)

lemma measurable_fmsfEdges [Countable V] : Measurable (fmsfEdges (G := G)) := by
  classical
  refine measurable_set_iff.2 fun e ↦ measurableSet_setOfPred.1 ?_
  have : {U : Labels G | e ∈ fmsfEdges U} = (⋃ F : {F : Finset G.edgeSet // ∃ (x : V)
      (c : G.Walk x x), c.IsCycle ∧ e.1 ∈ c.edges ∧ ∀ f : G.edgeSet, f ∈ F ↔ f.1 ∈ c.edges},
      ⋂ f ∈ (F : Finset G.edgeSet), {U | U f ≤ U e})ᶜ := by
    ext U
    rw [mem_compl_iff, mem_iUnion]
    refine not_congr ⟨fun ⟨x, c, h1, h2, h3⟩ ↦ ?_, fun ⟨⟨F, x, c, h1, h2, h3⟩, h4⟩ ↦ ?_⟩
    · have hfin : {f : G.edgeSet | f.1 ∈ c.edges}.Finite :=
        (List.finite_toSet c.edges).preimage Subtype.val_injective.injOn
      exact ⟨⟨hfin.toFinset, x, c, h1, h2, fun f ↦ hfin.mem_toFinset⟩,
        mem_iInter₂.2 fun f hf ↦ h3 f (hfin.mem_toFinset.1 hf)⟩
    · exact ⟨x, c, h1, h2, fun f hf ↦ mem_iInter₂.1 h4 f ((h3 f).2 hf)⟩
  rw [this]
  exact (MeasurableSet.iUnion fun F ↦ Finset.measurableSet_biInter _ fun f _ ↦
    measurableSet_le (measurable_pi_apply f) (measurable_pi_apply e)).compl

lemma deleted_shift' (t : G ≃g G) {U : Labels G} {e : G.edgeSet} (h : Deleted (shift t U) e) :
    Deleted U (t.mapEdgeSet e) := by
  obtain ⟨x, c, h1, h2, h3⟩ := h
  refine ⟨t x, c.map t.toHom, h1.map t.injective, ?_, fun f hf ↦ ?_⟩
  · rw [SimpleGraph.Walk.edges_map]; exact List.mem_map.2 ⟨e.1, h2, rfl⟩
  · rw [SimpleGraph.Walk.edges_map] at hf
    obtain ⟨f', h4, h5⟩ := List.mem_map.1 hf
    have h6 := h3 ⟨f', c.edges_subset_edgeSet h4⟩ h4
    rw [shift_apply, shift_apply] at h6
    have h7 : t.mapEdgeSet ⟨f', c.edges_subset_edgeSet h4⟩ = f := Subtype.ext h5
    rwa [h7] at h6

/-- The forest of the translated labels is the translated forest. -/
lemma fmsfEdges_shift (t : G ≃g G) (U : Labels G) :
    fmsfEdges (shift t U) = pull t (fmsfEdges U) := by
  ext e
  refine not_congr ⟨deleted_shift' t, fun h ↦ ?_⟩
  have e1 : shift t.symm (shift t U) = U := by
    ext f
    rw [shift_apply, shift_apply]
    exact congrArg (fun f ↦ (U f : ℝ)) (t.mapEdgeSet.apply_symm_apply f)
  have h1 := deleted_shift' t.symm (U := shift t U) (e := t.mapEdgeSet e) (by rwa [e1])
  have e2 : t.symm.mapEdgeSet (t.mapEdgeSet e) = e := t.mapEdgeSet.symm_apply_apply e
  rwa [e2] at h1

/-- The law of the free minimal spanning forest is invariant. -/
lemma map_pull_fmsf [Countable V] (t : G ≃g G) :
    ((law G).map fmsfEdges).map (pull t) = (law G).map fmsfEdges := by
  rw [Measure.map_map (measurable_pull t) measurable_fmsfEdges]
  have : pull t ∘ fmsfEdges = fmsfEdges ∘ shift t := funext fun U ↦ (fmsfEdges_shift t U).symm
  rw [this, ← Measure.map_map measurable_fmsfEdges (shift t).measurable,
    (measurePreserving_shift t).map_eq]

end MinimalSpanningForests
