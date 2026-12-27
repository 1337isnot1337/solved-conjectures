import GPScatteredReach

/-!
# Adding the first path vertex to the initial clique

Apply the first-entry orientation on the induced graph, as in
GPEndpointLower. The path and the clique may have arbitrary edges
between them. We only need one crossing to reach a clique vertex.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {I M : Finset V} {q : V} {s : V → ℕ}

/-- Prescribe a geodesic on M and direct its boundary into I. The
first vertex of M and all of I can be selected simultaneously. -/
private theorem first_in_clique (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U I) (ord : PathOrder U M s) (dis : Disjoint I M) (ne : M.Nonempty) :
    ∃ F, Orients U F ∧ I.card + 1 ≤ scoreOn F (I ∪ M) ∧ scoreOn F (I ∪ M) ≤ I.card + 2 ∧
      (∀ u ∈ M, ∀ v ∈ M, s u + 1 = s v → F u v) ∧
      (∀ u ∈ M, ∀ v ∈ I, U u v → F u v) := by
  let A := I ∪ M
  let H := univ.filter fun x : ↥A => (x : V) ∈ I
  let G : Arcs ↥A := fun u v => U u v
  let r (u : ↥A) := s u
  have mem (x : ↥A) : x ∈ H ↔ (x : V) ∈ I := by simp [H]
  have rest (x : ↥A) : x ∈ univ \ H ↔ (x : V) ∈ M := by
    simp only [mem_sdiff, mem_univ, true_and, mem]
    exact ⟨fun h => (mem_union.mp x.2).resolve_left h, fun h => disjoint_right.mp dis h⟩
  have image : H.image Subtype.val = I := by
    ext v
    constructor
    · rintro h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      exact (mem u).mp hu
    intro h
    exact mem_image.mpr ⟨⟨v, mem_union_left _ h⟩, (mem _).mpr h, rfl⟩
  have size : H.card = I.card := by
    simpa only [card_image_of_injective _ Subtype.val_injective] using congrArg Finset.card image
  have count : (univ \ H).card = M.card := by
    have n := card_sdiff_add_card_eq_card (subset_univ H)
    rw [card_univ, Fintype.card_coe, size, show A.card = _ from card_union_of_disjoint dis] at n
    omega
  have path : PathOrder G (univ \ H) r := by
    constructor
    · intro u hu
      rw [count]
      exact ord.lt _ ((rest _).mp hu)
    · intro j hj
      obtain ⟨x, hx, pos⟩ := ord.onto j (by rwa [count] at hj)
      exact ⟨⟨x, mem_union_right _ hx⟩, (rest _).mpr hx, pos⟩
    · exact fun u hu v hv eq => Subtype.ext
        (ord.inj _ ((rest _).mp hu) _ ((rest _).mp hv) eq)
    exact fun u hu v hv => ord.next _ ((rest _).mp hu) _ ((rest _).mp hv)
  have symG : ∀ u v, G u v ↔ G v u := fun u v => sym u v
  have irrG : ∀ u, ¬ G u u := fun u => loopless u
  obtain ⟨z, hz, _⟩ := path.onto 0 (by rw [count]; exact card_pos.mpr ne)
  have out := (mem_sdiff.mp hz).2
  obtain ⟨E, st, rank, gen⟩ := entry_start_order symG irrG path z out (by
    intro f _ _
    obtain ⟨D, o, dec, step⟩ := key_order symG irrG f
    refine ⟨D, o, ?_, fun u _ v _ => dec u v⟩
    intro u hu v _ w hw uv vw
    obtain ⟨uw, direct⟩ := step u v w uv vw
    exact direct (cl _ ((mem _).mp hu) _ ((mem _).mp hw) (fun e => uw (Subtype.ext e))))
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  let F : Arcs V := fun u v => if h : u ∈ A ∧ v ∈ A then E ⟨u,h.1⟩ ⟨v,h.2⟩ else D u v
  have same (u v : ↥A) : F u v ↔ E u v := by
    simp only [F, dite_eq_left (And.intro u.2 v.2)]
  have orient : Orients U F := by
    intro u v
    by_cases h : u ∈ A ∧ v ∈ A
    · simp only [F, dite_eq_left h, dite_eq_left h.symm]
      exact st.o ⟨u,h.1⟩ ⟨v,h.2⟩
    have k : ¬ (v ∈ A ∧ u ∈ A) := fun e => h e.symm
    simpa only [F, dite_eq_right h, dite_eq_right k] using o u v
  have low := score_bound E _ gen
  rw [card_insert_of_notMem out, size] at low
  have high := st.bound
  rw [size] at high
  have val : scoreOn F (I ∪ M) = score E := scoreOn_subtype same
  refine ⟨F, orient, low.trans_eq val.symm, val.trans_le high, ?_, ?_⟩
  · intro u hu v hv eq
    exact (same ⟨u, mem_union_right _ hu⟩ ⟨v, mem_union_right _ hv⟩).mpr
      (rank.next _ ((rest _).mpr hu) _ ((rest _).mpr hv) eq)
  intro u hu v hv e
  exact (same ⟨u, mem_union_right _ hu⟩ ⟨v, mem_union_left _ hv⟩).mpr
    (st.into (mem_sdiff.mp ((rest _).mpr hu)).2 ((mem _).mpr hv) e)

/-- The source reaches the path and a crossing neighbour in I. Thus
any avoiding set has order strictly below the size of the clique. -/
theorem scattered_next (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U I) (ord : PathOrder U M s) (dis : Disjoint I M)
    (hit : ∃ x ∈ M, ∃ y ∈ I, U x y) (start : ∃ z ∈ M, s z = 0 ∧ U q z) :
    ∃ F, Orients U F ∧ I.card + 1 ≤ scoreOn F (I ∪ M) ∧ scoreOn F (I ∪ M) ≤ I.card + 2 ∧
      ∀ T ⊆ I ∪ M, (∀ x ∈ T, ∀ n, ¬ Walk (sideWithSource U F (I ∪ M) q) n q x) →
        T.card < I.card := by
  obtain ⟨x, hx, y, hy, e⟩ := hit
  obtain ⟨F, o, low, high, step, into⟩ := first_in_clique sym loopless cl ord dis ⟨x,hx⟩
  have path := reach_prefix ord (show M ⊆ I ∪ M from subset_union_right) start step
  obtain ⟨n, w⟩ := reach_next (mem_union_right _ hx) (mem_union_left _ hy)
    (into _ hx _ hy e) (path _ hx)
  refine ⟨F, o, low, high, ?_⟩
  intro T sub avoid
  apply card_lt_card
  refine ⟨?_, fun contains => avoid _ (contains hy) n w⟩
  intro v hv
  apply (mem_union.mp (sub hv)).resolve_right
  intro vm
  obtain ⟨k, walk⟩ := path v vm
  exact avoid v hv k walk

end GPInterval.Rank.Pair
