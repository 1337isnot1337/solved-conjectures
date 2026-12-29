import Conjectures.WiredMinimalSpanningForestEnds.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The trees of the forest

For every labelling the wired minimal spanning forest has no cycle. If all labels are different and
the graph is infinite, connected and locally finite, then all its trees are infinite. The file also
proves that an infinite component of a locally finite graph contains a one-sided infinite simple
path from each of its vertices.
-/

open Set

namespace WiredMinimalSpanningForestEnds

variable {V : Type*} {G : SimpleGraph V}

/-- The wired minimal spanning forest is a forest. -/
theorem wmsf_isAcyclic (U : Labels G) : (wmsf G U).IsAcyclic := by
  classical
  intro v c hc
  have hG : ∀ e ∈ c.edges, e ∈ G.edgeSet := fun e he ↦ by
    have := c.edges_subset_edgeSet he
    induction e with
    | _ x y => exact this.1
  obtain ⟨e, he, hmax⟩ := c.edges.toFinset.attach.exists_max_image
    (fun e ↦ U ⟨e.1, hG e.1 (List.mem_toFinset.1 e.2)⟩) (by
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _
        (by simpa [← SimpleGraph.Walk.length_edges] using hc.ne_nil : c.edges ≠ [])
      exact ⟨⟨e, List.mem_toFinset.2 he⟩, Finset.mem_attach _ _⟩)
  obtain ⟨e, he'⟩ := e
  have hec := List.mem_toFinset.1 he'
  induction e with
  | _ x y =>
  have hadj : (wmsf G U).Adj x y := c.edges_subset_edgeSet hec
  refine not_reachable hadj ?_
  let K : SimpleGraph V := sub G {f | (f : Sym2 V) ∈ c.edges}
  have hK : ∀ e ∈ c.edges, e ∈ K.edgeSet := fun e he ↦ mem_edgeSet_sub.2 ⟨hG e he, he⟩
  have := (SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle (G := K) (v := x)
    (w := y)).2 ⟨v, c.transfer K hK, hc.transfer hK, by simpa using hec⟩
  refine this.2.mono ?_
  intro a b hab
  rw [SimpleGraph.deleteEdges_adj] at hab
  obtain ⟨⟨h1, h2⟩, h3⟩ := hab
  refine ⟨h1, fun h ↦ h3 (congrArg Subtype.val h), ?_⟩
  exact hmax ⟨s(a, b), List.mem_toFinset.2 h2⟩ (Finset.mem_attach _ _)

lemma finite_incident (hG : LocallyFinite G) (v : V) :
    {e : G.edgeSet | v ∈ (e : Sym2 V)}.Finite := by
  refine Finite.of_finite_image (f := Subtype.val) (((hG v).image fun y ↦ s(v, y)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨⟨e, he⟩, hv, rfl⟩
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 (show v ∈ e from hv)
  exact ⟨y, he, rfl⟩

/-- An extended path from `x ∈ K` to `y ∉ K`, where `K` is finite, contains an edge with exactly one
endpoint in `K`. -/
lemma ExtendedPath.exists_boundary {x y : V} (P : ExtendedPath G x y) {K : Set V} (hK : K.Finite)
    (hx : x ∈ K) (hy : y ∉ K) : ∃ a ∈ K, ∃ b ∉ K, s(a, b) ∈ P.edges := by
  cases P with
  | path p hp =>
    obtain ⟨d, hd, h1, h2⟩ := p.exists_boundary_dart K hx hy
    exact ⟨d.fst, h1, d.snd, h2, List.mem_map.2 ⟨d, hd, rfl⟩⟩
  | rays r s hr hs h0 _ _ =>
    by_contra! H
    have : ∀ n, r n ∈ K := fun n ↦ by
      induction n with
      | zero => rwa [h0]
      | succ n ih =>
        by_contra h
        exact H _ ih _ h (Or.inl ⟨n, rfl⟩)
    exact infinite_range_of_injective hr.1 (hK.subset (range_subset_iff.2 this))

/-- If all labels are different, then all trees of the forest are infinite. -/
theorem wmsf_supp_infinite [Infinite V] (hc : G.Connected) (hG : LocallyFinite G) {U : Labels G}
    (hU : Function.Injective U) (c : (wmsf G U).ConnectedComponent) : c.supp.Infinite := by
  intro hK
  have hfin : {e : G.edgeSet | ∃ a ∈ c.supp, ∃ b ∉ c.supp, (e : Sym2 V) = s(a, b)}.Finite := by
    refine (hK.biUnion fun v _ ↦ finite_incident hG v).subset ?_
    rintro e ⟨a, ha, b, hb, he⟩
    exact mem_biUnion ha (by simp [he])
  obtain ⟨v, rfl⟩ := c.exists_rep
  obtain ⟨w, hw⟩ := hK.exists_notMem
  obtain ⟨p⟩ := hc.preconnected v w
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart _
    (show v ∈ ((wmsf G U).connectedComponentMk v).supp from rfl) hw
  obtain ⟨⟨e, he⟩, ⟨a, ha, b, hb, hab⟩, hmin⟩ := hfin.exists_minimalFor U _
    ⟨⟨s(d.fst, d.snd), d.adj⟩, d.fst, h1, d.snd, h2, rfl⟩
  subst hab
  have hadj : (wmsf G U).Adj a b := by
    refine ⟨he, fun P hP ↦ ?_⟩
    obtain ⟨a', ha', b', hb', hf⟩ := P.exists_boundary hK ha hb
    refine ⟨⟨_, P.edges_subset hf⟩, hf, ?_⟩
    have hne : (⟨s(a, b), he⟩ : G.edgeSet) ≠ ⟨s(a', b'), P.edges_subset hf⟩ := fun h ↦
      hP (by have := congrArg Subtype.val h; dsimp only at this; rwa [this])
    by_contra hlt
    have hle := not_lt.1 hlt
    exact hne (hU (le_antisymm (hmin ⟨a', ha', b', hb', rfl⟩ hle) hle))
  refine hb ?_
  exact (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans ha

/-- König's lemma: an infinite component of a locally finite graph contains a one-sided infinite
simple path that starts at a given vertex. -/
lemma exists_ray {H : SimpleGraph V} (hH : LocallyFinite H) {x : V}
    (hx : {y | H.Reachable x y}.Infinite) : ∃ r : ℕ → V, IsRay H r ∧ r 0 = x := by
  let S : V → Set V := fun v ↦
    {w | H.Reachable x w ∧ H.Reachable v w ∧ H.dist x w = H.dist x v + H.dist v w}
  have step : ∀ v : {v : V // (S v).Infinite}, ∃ u : {v : V // (S v).Infinite},
      H.Adj v u ∧ H.dist x u = H.dist x v + 1 := by
    rintro ⟨v, hv⟩
    have hcov : S v \ {v} ⊆ ⋃ u ∈ H.neighborSet v,
        {w | w ∈ S u ∧ H.dist x u = H.dist x v + 1} := by
      rintro w ⟨⟨h1, h2, h3⟩, hne⟩
      obtain ⟨p, hp⟩ := h2.exists_walk_length_eq_dist
      cases p with
      | nil => exact (hne rfl).elim
      | @cons _ u _ h p =>
        have hxv : H.Reachable x v := h1.trans h2.symm
        have hd1 : H.dist u w ≤ p.length := SimpleGraph.dist_le p
        have hd2 : H.dist x u ≤ H.dist x v + H.dist v u := hxv.dist_triangle_left u
        have hd3 : H.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h
        have hd4 : H.dist x w ≤ H.dist x u + H.dist u w :=
          (hxv.trans h.reachable).dist_triangle_left w
        rw [SimpleGraph.Walk.length_cons] at hp
        exact mem_biUnion (show u ∈ H.neighborSet v from h)
          ⟨⟨h1, p.reachable, by omega⟩, by omega⟩
    have hinf : (⋃ u ∈ H.neighborSet v, {w | w ∈ S u ∧ H.dist x u = H.dist x v + 1}).Infinite :=
      (hv.sdiff (finite_singleton v)).mono hcov
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ H.neighborSet v,
        {w | w ∈ S u ∧ H.dist x u = H.dist x v + 1}.Infinite := by
      by_contra! h
      exact hinf ((hH v).biUnion fun u hu ↦ h u hu)
    obtain ⟨w, -, hw⟩ := hu'.nonempty
    exact ⟨⟨u, hu'.mono fun _ h ↦ h.1⟩, hu, hw⟩
  choose f hf using step
  have h0 : (S x).Infinite := hx.mono fun w hw ↦ ⟨hw, hw, by simp⟩
  let r : ℕ → {v : V // (S v).Infinite} := fun n ↦ f^[n] ⟨x, h0⟩
  have hr : ∀ n, r (n + 1) = f (r n) := fun n ↦ Function.iterate_succ_apply' f n _
  have hdist : ∀ n, H.dist x (r n) = n := fun n ↦ by
    induction n with
    | zero => exact SimpleGraph.dist_self
    | succ n ih => rw [hr, (hf _).2, ih]
  refine ⟨fun n ↦ (r n : V), ⟨fun m n h ↦ ?_, fun n ↦ ?_⟩, rfl⟩
  · rw [← hdist m, ← hdist n]
    exact congrArg _ h
  · rw [hr]
    exact (hf _).1

end WiredMinimalSpanningForestEnds
