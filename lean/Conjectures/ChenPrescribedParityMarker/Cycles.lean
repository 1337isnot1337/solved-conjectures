import Conjectures.ChenPrescribedParityMarker.Statement

/-!
# Cycles that use one marker

The marker edges form a matching of a graph `H`.  A cycle through exactly one marker is the same as a
simple path between its ends in the graph without markers, with the same vertices and one edge more.
-/

namespace ChenPrescribedParityMarker

variable {V ι : Type}

/-- Opening a cycle at one of its edges. -/
lemma open_cycle {H : SimpleGraph V} {u a b : V} (c : H.Walk u u) (hc : c.IsCycle)
    (hab : s(a, b) ∈ c.edges) : ∃ p : H.Walk a b, p.IsPath ∧ p.length + 1 = c.length ∧
      (∀ v, v ∈ p.support ↔ v ∈ c.support) ∧ c.edges.Perm (s(a, b) :: p.edges) := by
  classical
  have ha : a ∈ c.support := c.fst_mem_support_of_mem_edges hab
  suffices h : ∀ c : H.Walk a a, c.IsCycle → s(a, b) ∈ c.edges → ∃ p : H.Walk a b, p.IsPath ∧
      p.length + 1 = c.length ∧ (∀ v, v ∈ p.support ↔ v ∈ c.support) ∧
      c.edges.Perm (s(a, b) :: p.edges) by
    obtain ⟨p, h1, h2, h3, h4⟩ := h (c.rotate a ha) (hc.rotate ha)
      ((c.rotate_edges a ha).perm.mem_iff.mpr hab)
    refine ⟨p, h1, by simpa using h2, fun v => ?_, ((c.rotate_edges a ha).perm.symm).trans h4⟩
    rw [h3]; exact c.mem_support_rotate_iff a ha
  intro c hc hab
  cases c with
  | nil => simp at hab
  | @cons _ x _ h q =>
    obtain ⟨hq, he⟩ := (SimpleGraph.Walk.cons_isCycle_iff q h).mp hc
    rw [SimpleGraph.Walk.edges_cons] at hab
    by_cases hx : s(a, b) = s(a, x)
    · have hbx : b = x := Sym2.congr_right.mp hx
      subst hbx
      refine ⟨q.reverse, hq.reverse, by simp, fun v => ?_, ?_⟩
      · simp only [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_cons,
          List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ q.end_mem_support) id⟩
      · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_reverse]
        exact (List.reverse_perm _).symm.cons _
    · have hab' : s(a, b) ∈ q.reverse.edges := by
        simpa using (List.mem_cons.mp hab).resolve_left hx
      obtain ⟨r0, hr0⟩ : ∃ r0, r0 = q.reverse := ⟨_, rfl⟩
      rw [← hr0] at hab'
      have hqr : q = r0.reverse := by rw [hr0]; simp
      have hr0p : r0.IsPath := hr0 ▸ hq.reverse
      cases r0 with
      | nil => simp at hab'
      | @cons _ y _ h' r =>
        obtain ⟨hr, har⟩ := (SimpleGraph.Walk.cons_isPath_iff h' r).mp hr0p
        rw [SimpleGraph.Walk.edges_cons] at hab'
        have hby : b = y := by
          rcases List.mem_cons.mp hab' with h1 | h1
          · exact Sym2.congr_right.mp h1
          · exact absurd (r.fst_mem_support_of_mem_edges h1) har
        subst hby
        refine ⟨.cons h r.reverse, ?_, ?_, fun v => ?_, ?_⟩
        · rw [SimpleGraph.Walk.cons_isPath_iff]
          exact ⟨hr.reverse, by simpa using har⟩
        · rw [hqr]; simp
        · have hb : b ∈ r.support := r.start_mem_support
          rw [hqr]
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_reverse,
            List.mem_cons, List.mem_reverse]
          tauto
        · rw [hqr]
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_reverse, List.reverse_cons]
          refine (List.Perm.trans (List.Perm.cons _ (List.perm_append_singleton _ _)) ?_)
          exact List.Perm.swap _ _ _

/-- The graph without the marker edges. -/
def Supply (H : SimpleGraph V) (d : ι × Bool ↪ V) : SimpleGraph V :=
  H.deleteEdges (Set.range fun i => s(d (i, false), d (i, true)))

/-- A cycle of `H` that uses the marker `i` and no other marker, and whose length has the parity
prescribed for `i`. -/
def MarkerCycle (H : SimpleGraph V) (d : ι × Bool ↪ V) (even : ι → Bool) (i : ι) {u : V}
    (c : H.Walk u u) : Prop :=
  c.IsCycle ∧ (∀ j, s(d (j, false), d (j, true)) ∈ c.edges ↔ j = i) ∧ (Even c.length ↔ even i = true)

lemma marker_inj (d : ι × Bool ↪ V) {i j : ι}
    (h : s(d (i, false), d (i, true)) = s(d (j, false), d (j, true))) : i = j := by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact (Prod.ext_iff.mp (d.injective h1)).1
  · exact (Prod.ext_iff.mp (d.injective h1)).1

lemma mapLe_data {G H : SimpleGraph V} (h : G ≤ H) {a b : V} (p : G.Walk a b) :
    (p.mapLe h).edges = p.edges ∧ (p.mapLe h).length = p.length ∧
      (p.mapLe h).support = p.support := by
  simp

/-- Closing an eligible path by its marker. -/
lemma close_path {H : SimpleGraph V} {d : ι × Bool ↪ V} (hd : ∀ i, H.Adj (d (i, false)) (d (i, true)))
    {even : ι → Bool} {i : ι} {p : (Supply H d).Walk (d (i, false)) (d (i, true))}
    (hp : Eligible (Supply H d) d (fun i => !even i) i p) :
    ∃ c : H.Walk (d (i, true)) (d (i, true)), MarkerCycle H d even i c ∧
      ∀ v, v ∈ c.support ↔ v ∈ p.support := by
  let p' := p.mapLe (SimpleGraph.deleteEdges_le _ : Supply H d ≤ H)
  have he : ∀ j, s(d (j, false), d (j, true)) ∉ p'.edges := by
    intro j hj
    have h1 : s(d (j, false), d (j, true)) ∈ p.edges := by
      have h2 : p'.edges = p.edges := (mapLe_data _ p).1
      exact h2 ▸ hj
    have h2 := p.edges_subset_edgeSet h1
    simp [Supply] at h2
  refine ⟨.cons (hd i).symm p', ⟨?_, fun j => ?_, ?_⟩, fun v => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨(SimpleGraph.Walk.isPath_mapLe _).mpr hp.1, by rw [Sym2.eq_swap]; exact he i⟩
  · rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact marker_inj d (h.trans Sym2.eq_swap)
      · exact absurd h (he j)
    · rintro rfl; exact Or.inl Sym2.eq_swap
  · have h1 : Even p.length ↔ (!even i) = true := hp.2
    have h2 : p'.length = p.length := (mapLe_data _ p).2.1
    rw [SimpleGraph.Walk.length_cons, h2, Nat.even_add_one, h1]
    cases even i <;> simp
  · rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    have h2 : p'.support = p.support := (mapLe_data _ p).2.2
    rw [h2]
    exact ⟨fun h => h.elim (fun h => h ▸ p.end_mem_support) id, Or.inr⟩

/-- Opening a marker cycle at its marker. -/
lemma open_marker {H : SimpleGraph V} {d : ι × Bool ↪ V} {even : ι → Bool} {i : ι} {u : V}
    {c : H.Walk u u} (hc : MarkerCycle H d even i c) :
    ∃ p : (Supply H d).Walk (d (i, false)) (d (i, true)),
      Eligible (Supply H d) d (fun i => !even i) i p ∧ ∀ v, v ∈ p.support ↔ v ∈ c.support := by
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨p, p1, p2, p3, p4⟩ := open_cycle c h1 ((h2 i).mpr rfl)
  have hnd : (s(d (i, false), d (i, true)) :: p.edges).Nodup := p4.nodup_iff.mp h1.edges_nodup
  have he : ∀ e ∈ p.edges, e ∈ (Supply H d).edgeSet := by
    intro e he
    rw [Supply, SimpleGraph.edgeSet_deleteEdges]
    refine ⟨p.edges_subset_edgeSet he, ?_⟩
    rintro ⟨j, rfl⟩
    have hj := (h2 j).mp (p4.mem_iff.mpr (List.mem_cons_of_mem _ he))
    subst hj
    exact (List.nodup_cons.mp hnd).1 he
  refine ⟨p.transfer _ he, ⟨p1.transfer he, ?_⟩, fun v => by simpa using p3 v⟩
  rw [SimpleGraph.Walk.length_transfer]
  rw [← p2, Nat.even_add_one] at h3
  cases h : even i <;> simp [h] at h3 ⊢ <;> tauto

/-- **Chen's prescribed-parity exact-one-marker conjecture**, in terms of cycles.  The markers are
pairwise disjoint edges of `H`.  For every `t` there is a bound such that either `t` different
markers have cycles that use exactly this marker, with the prescribed parities of the lengths and at
most two cycles through each vertex, or at most `bound` vertices meet all such cycles. -/
theorem marker_packing_or_cover (t : ℕ) : ∃ bound : ℕ, ∀ (V ι : Type) [Fintype V]
    (H : SimpleGraph V) (d : ι × Bool ↪ V) (even : ι → Bool),
    (∀ i, H.Adj (d (i, false)) (d (i, true))) →
    (∃ (I : Fin t ↪ ι) (u : Fin t → V) (c : ∀ j, H.Walk (u j) (u j)),
      (∀ j, MarkerCycle H d even (I j) (c j)) ∧ ∀ v, Set.ncard {j | v ∈ (c j).support} ≤ 2) ∨
    ∃ S : Finset V, S.card ≤ bound ∧ ∀ (i : ι) (u : V) (c : H.Walk u u), MarkerCycle H d even i c →
      ∃ v ∈ S, v ∈ c.support := by
  obtain ⟨f, hf⟩ := parity_packing_or_cover t
  refine ⟨f, fun V ι _ H d even hd => ?_⟩
  rcases hf V ι (Supply H d) d (fun i => !even i) with ⟨I, P, hP, hc⟩ | ⟨S, hS, hh⟩
  · left
    choose c hc1 hc2 using fun j => close_path hd (hP j)
    refine ⟨I, _, c, hc1, fun v => ?_⟩
    have : {j | v ∈ (c j).support} = {j | v ∈ (P j).support} := by
      ext j; exact hc2 j v
    rw [this]; exact hc v
  · refine Or.inr ⟨S, hS, fun i u c hc => ?_⟩
    obtain ⟨p, hp, hs⟩ := open_marker hc
    obtain ⟨v, hv, hvp⟩ := hh i p hp
    exact ⟨v, hv, (hs v).mp hvp⟩

end ChenPrescribedParityMarker
