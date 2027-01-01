import Conjectures.MinimalSpanningForests

/-!
# The free minimal spanning forest and several infinite clusters

Two vertices in different infinite clusters of `G[p]` are in different trees of the free minimal
spanning forest, if `G[q]` has exactly one infinite cluster for some `q > p` arbitrarily close to `p`.
This is the theorem of Lyons, Peres and Schramm that is cited in Remark 1 of Section 8.
-/

open MeasureTheory Set
open WiredMinimalSpanningForestEnds (Labels law sub openGraph)
open MinimalSpanningForests (OneInfinite oneInfinite_iff UniqueAt pu fmsf Deleted
  HasInvariantSpanningTree)

namespace UniquenessThresholdSpanningTrees

variable {V : Type*} {G : SimpleGraph V}

/-- A trail is cut into two parts at each of its edges. -/
lemma exists_split {H : SimpleGraph V} {e : Sym2 V} {x y : V} (w : H.Walk x y) (hw : w.IsTrail)
    (he : e ∈ w.edges) : ∃ a b, e = s(a, b) ∧ ∃ (w₁ : H.Walk x a) (w₂ : H.Walk b y),
      ∀ f, f ∈ w₁.edges ∨ f ∈ w₂.edges → f ∈ w.edges ∧ f ≠ e := by
  induction w with
  | nil => simp at he
  | @cons u v y h w ih =>
    obtain ⟨h1, h2⟩ := SimpleGraph.Walk.isTrail_cons h w |>.1 hw
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    by_cases heq : e = s(u, v)
    · refine ⟨u, v, heq, .nil, w, fun f hf ↦ ?_⟩
      have hf' : f ∈ w.edges := by simpa using hf
      refine ⟨List.mem_cons_of_mem _ hf', fun h3 ↦ h2 ?_⟩
      rwa [← heq, ← h3]
    · obtain ⟨a, b, h3, w₁, w₂, h4⟩ := ih h1 (he.resolve_left heq)
      refine ⟨a, b, h3, .cons h w₁, w₂, fun f hf ↦ ?_⟩
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hf
      rcases hf with (rfl | hf) | hf
      · exact ⟨List.mem_cons_self, Ne.symm heq⟩
      · exact ⟨List.mem_cons_of_mem _ (h4 f (Or.inl hf)).1, (h4 f (Or.inl hf)).2⟩
      · exact ⟨List.mem_cons_of_mem _ (h4 f (Or.inr hf)).1, (h4 f (Or.inr hf)).2⟩

/-- If the endpoints of an edge are joined by other edges with labels that are not larger, then the
edge is not in the forest. -/
lemma deleted_of_walk {U : Labels G} {a b : V} (h : G.Adj a b) (w : G.Walk b a)
    (hw : ∀ f : G.edgeSet, f.1 ∈ w.edges → U f ≤ U ⟨s(a, b), h⟩ ∧ f.1 ≠ s(a, b)) :
    Deleted U ⟨s(a, b), h⟩ := by
  classical
  have h1 : ∀ f, f ∈ w.bypass.edges → f ∈ w.edges := fun f hf ↦ w.edges_bypass_subset_edges hf
  refine ⟨a, .cons h w.bypass, SimpleGraph.Path.cons_isCycle ⟨_, w.bypass_isPath⟩ h fun h2 ↦
    (hw ⟨_, h⟩ (h1 _ h2)).2 rfl, ?_, fun f hf ↦ ?_⟩
  · rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self
  · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hf
    rcases hf with hf | hf
    · exact (congrArg U (Subtype.ext hf)).le
    · exact (hw f (h1 _ hf)).1

/-- The deterministic part. -/
lemma not_connected_fmsf {U : Labels G} {p : ℝ}
    (hq : ∀ q > p, ∃ q' > p, q' ≤ q ∧ OneInfinite (openGraph U q')) {x y : V}
    (hx : {z | (openGraph U p).Reachable x z}.Infinite)
    (hy : {z | (openGraph U p).Reachable y z}.Infinite)
    (hxy : ¬ (openGraph U p).Reachable x y) : ¬ (fmsf G U).Connected := by
  classical
  intro hc
  have hle : fmsf G U ≤ G := WiredMinimalSpanningForestEnds.sub_le _
  obtain ⟨w, hw⟩ := (hc.preconnected x y).exists_isPath
  have hG : ∀ f ∈ w.edges, f ∈ G.edgeSet := fun f hf ↦
    SimpleGraph.edgeSet_mono hle (w.edges_subset_edgeSet hf)
  let E := w.edges.toFinset.attach
  let l : {f // f ∈ w.edges.toFinset} → ℝ := fun f ↦ U ⟨f.1, hG _ (List.mem_toFinset.1 f.2)⟩
  have hne : ∃ f, p < l f := by
    by_contra hcon
    push Not at hcon
    refine hxy ⟨w.transfer _ fun f hf ↦ ?_⟩
    have h1 := hcon ⟨f, List.mem_toFinset.2 hf⟩
    have h2 := hG f hf
    revert h1 h2
    induction f using Sym2.ind with
    | h a b => exact fun h1 h2 ↦ ⟨h2, h1⟩
  obtain ⟨f₀, hf₀⟩ := hne
  obtain ⟨e, -, hmax⟩ := Finset.exists_max_image E l ⟨f₀, Finset.mem_attach _ _⟩
  have hpe : p < l e := hf₀.trans_le (hmax f₀ (Finset.mem_attach _ _))
  obtain ⟨q, h1, h2, h3⟩ := hq ((p + l e) / 2) (by linarith)
  have hqe : q < l e := by linarith
  have hmono : openGraph U p ≤ openGraph U q := fun a b ⟨h, h'⟩ ↦ ⟨h, h'.trans h1.le⟩
  have h4 : (openGraph U q).Reachable y x := (oneInfinite_iff.1 h3).2 y x
    (hy.mono fun z hz ↦ hz.mono hmono) (hx.mono fun z hz ↦ hz.mono hmono)
  obtain ⟨w'⟩ := h4
  have hew := List.mem_toFinset.1 e.2
  obtain ⟨a, b, h5, w₁, w₂, h6⟩ := exists_split w hw.isTrail hew
  have hab : G.Adj a b := by have := hG _ hew; rwa [h5] at this
  have hle' : openGraph U q ≤ G := fun _ _ h ↦ h.1
  have he' : U ⟨s(a, b), hab⟩ = U ⟨e.1, hG _ hew⟩ := congrArg U (Subtype.ext h5.symm)
  have h7 : ∀ f (hf : f ∈ G.edgeSet), f ∈ w'.edges → (U ⟨f, hf⟩ : ℝ) ≤ q := by
    intro f hf h
    have h1 := w'.edges_subset_edgeSet h
    clear h
    induction f using Sym2.ind with
    | h c d => exact h1.2
  have h11 : Deleted U ⟨s(a, b), hab⟩ := by
    refine deleted_of_walk hab ((w₂.mapLe hle).append ((w'.mapLe hle').append (w₁.mapLe hle)))
      fun f hf ↦ ?_
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, List.mem_append,
      List.mem_append, SimpleGraph.Walk.edges_mapLe_eq_edges, SimpleGraph.Walk.edges_mapLe_eq_edges,
      SimpleGraph.Walk.edges_mapLe_eq_edges] at hf
    have h8 : f.1 ∈ w₁.edges ∨ f.1 ∈ w₂.edges →
        U f ≤ U ⟨s(a, b), hab⟩ ∧ f.1 ≠ s(a, b) := fun h ↦ by
      obtain ⟨h9, h10⟩ := h6 _ h
      rw [he']
      exact ⟨hmax ⟨f.1, List.mem_toFinset.2 h9⟩ (Finset.mem_attach _ _),
        fun h ↦ h10 (h.trans h5.symm)⟩
    rcases hf with hf | hf | hf
    · exact h8 (Or.inr hf)
    · have h9 : (U f : ℝ) ≤ q := h7 f.1 f.2 hf
      have h10 : (U f : ℝ) < U ⟨s(a, b), hab⟩ := by rw [he']; exact h9.trans_lt hqe
      refine ⟨h10.le, fun h ↦ h10.ne ?_⟩
      rw [show f = ⟨s(a, b), hab⟩ from Subtype.ext h]
    · exact h8 (Or.inl hf)
  have h8 := w.edges_subset_edgeSet hew
  rw [h5] at h8
  obtain ⟨h9, h10⟩ := h8
  exact h10 h11

/-- **Remark 1 of Section 8**, a theorem of Lyons, Peres and Schramm. Suppose that `G[p]` has almost
surely exactly one infinite cluster for every `p > p_u`. If `G[p_u]` has almost surely more than one
infinite cluster, then the free minimal spanning forest is almost surely not connected. -/
theorem ae_not_connected_fmsf (h : ∀ p > pu G, UniqueAt G p)
    (h1 : ∀ᵐ U ∂law G, 1 < {c : (openGraph U (pu G)).ConnectedComponent | c.supp.Infinite}.encard) :
    ∀ᵐ U ∂law G, ¬ (fmsf G U).Connected := by
  have h2 : ∀ᵐ U ∂law G, ∀ n : ℕ, OneInfinite (openGraph U (pu G + 1 / (n + 1))) :=
    ae_all_iff.2 fun n ↦ h _ (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                 linarith)
  filter_upwards [h1, h2] with U h3 h4
  obtain ⟨c, d, hc, hd, hcd⟩ := one_lt_encard_iff.1 h3
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h x =>
  induction d using SimpleGraph.ConnectedComponent.ind with
  | h y =>
  have hs : ∀ x, ((openGraph U (pu G)).connectedComponentMk x).supp =
      {y | (openGraph U (pu G)).Reachable x y} := fun x ↦ by
    ext y; exact SimpleGraph.ConnectedComponent.eq.trans SimpleGraph.reachable_comm
  refine not_connected_fmsf (p := pu G) (fun q hq ↦ ?_) (x := x) (y := y) ?_ ?_ fun hr ↦
    hcd (SimpleGraph.ConnectedComponent.eq.2 hr)
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hq)
    exact ⟨_, lt_add_of_pos_right _ (by positivity), by linarith, h4 n⟩
  · rw [← hs]; exact hc
  · rw [← hs]; exact hd

/-- If a Cayley graph has no random spanning tree with an invariant law, then the free minimal
spanning forest is not almost surely a tree. -/
theorem not_ae_isTree_fmsf {Γ : Type*} [Group Γ] [Countable Γ] {S : Set Γ}
    (h : ¬ HasInvariantSpanningTree S) :
    ¬ ∀ᵐ U ∂law (SimpleGraph.mulCayley S), (fmsf (SimpleGraph.mulCayley S) U).IsTree := fun h1 ↦
  h ⟨(law _).map MinimalSpanningForests.fmsfEdges,
    (Measure.isProbabilityMeasure_map_iff
      MinimalSpanningForests.measurable_fmsfEdges.aemeasurable).2 inferInstance,
    (ae_map_iff MinimalSpanningForests.measurable_fmsfEdges.aemeasurable
      MinimalSpanningForests.measurableSet_isTree).2 h1,
    fun _ ↦ MinimalSpanningForests.map_pull_fmsf _⟩

end UniquenessThresholdSpanningTrees
