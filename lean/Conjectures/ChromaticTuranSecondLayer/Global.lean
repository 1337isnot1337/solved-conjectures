import Conjectures.ChromaticTuranSecondLayer.Ident

/-!
# A tight rule system is a join of path blocks
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {P R : Type*} [Fintype P] [Fintype R] {T : SimpleGraph P} {root : R → P}
  {S : R → Finset (Sym2 P)}

lemma comp_mem_comps (i : P) : comp T i ∈ comps T := mem_image_of_mem _ (mem_univ _)

lemma eq_comp {C : Finset P} (hC : C ∈ comps T) {i : P} (hi : i ∈ C) : C = comp T i := by
  obtain ⟨j, -, rfl⟩ := mem_image.1 hC
  exact comp_eq (mem_comp.1 hi)

/-- The components of the forest are paths, indexed by `ι`, with chosen orientations. -/
structure Layout (T : SimpleGraph P) (root : R → P) (S : R → Finset (Sym2 P)) {ι : Type*}
    (c : ι → ℕ) (C : ι → Finset P) (v : ι → ℕ → P) : Prop where
  le : ∀ b, c b ≤ 3
  mem : ∀ b, C b ∈ comps T
  inj : Function.Injective C
  cover : ∀ i, ∃ b, i ∈ C b
  path : ∀ b, PathOn T (C b) (c b) (v b)
  oriented : ∀ b, Oriented T root S (c b) (v b)

namespace Layout

variable {ι : Type*} {c : ι → ℕ} {C : ι → Finset P} {v : ι → ℕ → P} (L : Layout T root S c C v)

include L

lemma block_unique {b b' : ι} {i : P} (h : i ∈ C b) (h' : i ∈ C b') : b = b' :=
  L.inj ((eq_comp (L.mem b) h).trans (eq_comp (L.mem b') h').symm)

lemma exists_pos (i : P) : ∃ b, ∃ a ≤ c b, v b a = i := by
  obtain ⟨b, hb⟩ := L.cover i
  exact ⟨b, ((L.path b).mem i).1 hb⟩

lemma mem_block {b : ι} {a : ℕ} (ha : a ≤ c b) : v b a ∈ C b := ((L.path b).mem _).2 ⟨a, ha, rfl⟩

lemma pos_unique {b b' : ι} {a a' : ℕ} (ha : a ≤ c b) (ha' : a' ≤ c b') (h : v b a = v b' a') :
    b = b' ∧ a = a' := by
  have h1 : b = b' := L.block_unique (L.mem_block ha) (h ▸ L.mem_block ha')
  subst h1
  exact ⟨rfl, (L.path b).inj a ha a' ha' h⟩

lemma exists_edge (e : T.edgeSet) : ∃ b, ∃ a < c b, e.1 = edgeAt (v b) a := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨b, a, ha, rfl⟩ := L.exists_pos i
    obtain ⟨a', ha', h⟩ := (L.path b).eq_edgeAt he (L.mem_block ha)
      (fun i hi l h => comps_closed (L.mem b) hi h) (Sym2.mem_mk_left _ _)
    exact ⟨b, a', ha', h⟩

/-- The block of a vertex. -/
noncomputable def blk (i : P) : ι := (L.exists_pos i).choose

/-- The position of a root on its path. -/
noncomputable def pos (i : P) : Fin 4 :=
  ⟨(L.exists_pos i).choose_spec.choose, by
    have := (L.exists_pos i).choose_spec.choose_spec.1
    have := L.le (L.exists_pos i).choose
    omega⟩

lemma pos_spec (i : P) : (L.pos i).val ≤ c (L.blk i) ∧ v (L.blk i) (L.pos i) = i :=
  (L.exists_pos i).choose_spec.choose_spec

lemma root_iff {i : P} {b : ι} {a : Fin 4} (ha : a.val ≤ c b) :
    L.blk i = b ∧ L.pos i = a ↔ i = v b a := by
  obtain ⟨h1, h2⟩ := L.pos_spec i
  constructor
  · rintro ⟨rfl, rfl⟩; exact h2.symm
  · intro h
    obtain ⟨h3, h4⟩ := L.pos_unique h1 ha (h2.trans h)
    exact ⟨h3, Fin.ext h4⟩

lemma mem_blk (i : P) : i ∈ C (L.blk i) := by
  obtain ⟨h1, h2⟩ := L.pos_spec i
  have h3 := L.mem_block h1
  rwa [h2] at h3

/-- The block of an edge. -/
noncomputable def eblk (e : T.edgeSet) : ι := (L.exists_edge e).choose

/-- The position of an edge on its path. -/
noncomputable def epos (e : T.edgeSet) : Fin 3 :=
  ⟨(L.exists_edge e).choose_spec.choose, by
    have := (L.exists_edge e).choose_spec.choose_spec.1
    have := L.le (L.exists_edge e).choose
    omega⟩

lemma epos_spec (e : T.edgeSet) :
    (L.epos e).val < c (L.eblk e) ∧ e.1 = edgeAt (v (L.eblk e)) (L.epos e) :=
  (L.exists_edge e).choose_spec.choose_spec

lemma edge_unique {b b' : ι} {a a' : ℕ} (ha : a < c b) (ha' : a' < c b')
    (h : edgeAt (v b) a = edgeAt (v b') a') : b = b' ∧ a = a' := by
  have h1 : v b a ∈ edgeAt (v b') a' := h ▸ Sym2.mem_mk_left _ _
  have h2 : b = b' := by
    rcases Sym2.mem_iff.1 h1 with h2 | h2
    · exact (L.pos_unique ha.le ha'.le h2).1
    · exact (L.pos_unique ha.le ha' h2).1
  subst h2
  exact ⟨rfl, (L.path b).edgeAt_inj ha ha' h⟩

lemma edge_iff {e : T.edgeSet} {b : ι} {a : Fin 3} (ha : a.val < c b) :
    L.eblk e = b ∧ L.epos e = a ↔ e.1 = edgeAt (v b) a := by
  obtain ⟨h1, h2⟩ := L.epos_spec e
  constructor
  · rintro ⟨rfl, rfl⟩; exact h2
  · intro h
    obtain ⟨h3, h4⟩ := L.edge_unique h1 ha (h2.symm.trans h)
    exact ⟨h3, Fin.ext h4⟩

variable {p : Picks T root S} (ht : Tightened p) (h : RuleSys T root S)

omit L in
lemma marks_ne {c : ℕ} (hc : c ≤ 3) {y : Fin 4 × Finset (Fin 3)} (hy : y ∈ marks c) :
    y.2 ≠ ends c y.1 := by
  have h1 : ∀ c ≤ 3, ∀ y ∈ marks c, y.2 ≠ ends c y.1 := by
    intro c hc; interval_cases c <;> decide
  exact h1 c hc y hy

omit L in
lemma mem_cells_cases {c : ℕ} {y : Fin 4 × Finset (Fin 3)} (hy : Sum.inl y ∈ cells c) :
    y.2 = ends c y.1 ∨ y ∈ marks c := by
  simp only [cells, ordCell, mem_union, mem_image, mem_filter, mem_univ, true_and, Sum.inl.injEq,
    exists_eq_right, reduceCtorEq, and_false, exists_false, or_false] at hy
  rcases hy with ⟨i, -, rfl⟩ | hy
  · exact Or.inl rfl
  · exact Or.inr hy

omit L in
lemma cells_of_cases {c : ℕ} {y : Fin 4 × Finset (Fin 3)} (ha : y.1.val ≤ c)
    (hy : y.2 = ends c y.1 ∨ y ∈ marks c) : Sum.inl y ∈ cells c := by
  rcases hy with hy | hy
  · have : Sum.inl y = ordCell c y.1 := by rw [ordCell, ← hy]
    rw [this]; exact ordCell_mem ha
  · simp only [cells, mem_union]
    exact Or.inl (Or.inr (mem_image_of_mem _ hy))

include ht h

lemma type_cell (x : R) :
    Sum.inl (L.pos (root x), missPos S (c (L.blk (root x))) (v (L.blk (root x))) x)
      ∈ cells (c (L.blk (root x))) := by
  obtain ⟨h1, h2⟩ := L.pos_spec (root x)
  exact cells_of_cases h1 (type_mem ht h (L.mem _) (L.path _) (L.le _) (L.oriented _) h1 h2.symm)

/-- The cell of a vertex of the rule graph. -/
noncomputable def cellOf : R ⊕ T.edgeSet → JoinCell c
  | Sum.inl x => ⟨L.blk (root x), _, L.type_cell ht h x⟩
  | Sum.inr e => ⟨L.eblk e, Sum.inr (L.epos e), mem_cells_inr.2 (L.epos_spec e).1⟩

/-- **The adjacency rule is that of the join of path blocks.** -/
theorem adj_cellOf (a b : R ⊕ T.edgeSet) : (ruleGraph T root S).Adj a b ↔
    (joinGraph c).Adj (L.cellOf ht h a) (L.cellOf ht h b) := by
  have hxe : ∀ x e, (ruleGraph T root S).Adj (Sum.inl x) (Sum.inr e) ↔
      (joinGraph c).Adj (L.cellOf ht h (Sum.inl x)) (L.cellOf ht h (Sum.inr e)) := by
    intro x e
    rw [rule_inl_inr]
    obtain ⟨h1, h2⟩ := L.pos_spec (root x)
    obtain ⟨h3, h4⟩ := L.epos_spec e
    by_cases hb : L.blk (root x) = L.eblk e
    · have h5 : L.epos e ∈ missPos S (c (L.blk (root x))) (v (L.blk (root x))) x ↔ e.1 ∈ S x := by
        rw [mem_missPos, hb, ← h4]; exact ⟨fun h => h.2, fun h => ⟨h3, h⟩⟩
      refine ⟨fun h => Or.inr fun h' => h (h5.1 h'), fun h => ?_⟩
      rcases h with h | h
      · exact absurd hb h
      · exact fun h' => h (h5.2 h')
    · refine iff_of_true (fun he => hb ?_) (Or.inl hb)
      obtain ⟨a, ha, h5⟩ := missed_subset ht h (L.mem _) (L.path _)
        (L.mem_blk (root x)) he
      exact (L.edge_unique ha h3 (h5.symm.trans h4)).1
  rcases a with x | e <;> rcases b with y | e'
  · rw [rule_inl_inl]
    obtain ⟨h1, h2⟩ := L.pos_spec (root x)
    obtain ⟨h3, h4⟩ := L.pos_spec (root y)
    by_cases hb : L.blk (root x) = L.blk (root y)
    · have key : ∀ x y : R, L.blk (root x) = L.blk (root y) →
          (L.pos (root x)).val ≤ (L.pos (root y)).val →
          (¬ Avoid T (S x ∪ S y) (root x) (root y) ↔
            cellAdj (L.cellOf ht h (Sum.inl x)).2.1 (L.cellOf ht h (Sum.inl y)).2.1) := by
        intro x y hb hle
        obtain ⟨h1, h2⟩ := L.pos_spec (root x)
        obtain ⟨h3, h4⟩ := L.pos_spec (root y)
        have h5 := (L.path (L.blk (root x))).avoid_iff h.acyclic (E := S x ∪ S y) hle (hb ▸ h3)
        rw [h2] at h5
        rw [← hb] at h4 h3
        rw [h4] at h5
        have h6 := L.le (L.blk (root x))
        rw [h5]
        simp only [cellOf, cellAdj]
        push Not
        constructor
        · rintro ⟨e, h7, h8, h9⟩
          refine ⟨⟨e, by omega⟩, by simpa [hle] using h7, by simpa [hle] using h8, ?_⟩
          rw [mem_missPos, mem_missPos, ← hb]
          exact (mem_union.1 h9).imp (fun h => ⟨by simp only; omega, h⟩)
            fun h => ⟨by simp only; omega, h⟩
        · rintro ⟨e, h7, h8, h9⟩
          rw [min_eq_left hle] at h7
          rw [max_eq_right hle] at h8
          refine ⟨e.val, h7, h8, mem_union.2 ?_⟩
          rw [mem_missPos, mem_missPos, ← hb] at h9
          exact h9.imp (fun h => h.2) fun h => h.2
      have h6 : (joinGraph c).Adj (L.cellOf ht h (Sum.inl x)) (L.cellOf ht h (Sum.inl y)) ↔
          cellAdj (L.cellOf ht h (Sum.inl x)).2.1 (L.cellOf ht h (Sum.inl y)).2.1 :=
        ⟨fun h7 => h7.resolve_left (not_not.2 hb), Or.inr⟩
      rw [h6]
      rcases le_total (L.pos (root x)).val (L.pos (root y)).val with hle | hle
      · exact key x y hb hle
      · have h7 := key y x hb.symm hle
        have h8 : cellAdj (L.cellOf ht h (Sum.inl y)).2.1 (L.cellOf ht h (Sum.inl x)).2.1 ↔
            cellAdj (L.cellOf ht h (Sum.inl x)).2.1 (L.cellOf ht h (Sum.inl y)).2.1 :=
          cellGraph.adj_comm (L.cellOf ht h (Sum.inl y)).2.1 (L.cellOf ht h (Sum.inl x)).2.1
        rw [← h8, ← h7, union_comm]
        exact not_congr ⟨Avoid.symm, Avoid.symm⟩
    · refine iff_of_true (fun ha => hb ?_) (Or.inl hb)
      refine L.block_unique (i := root y) ?_ (L.mem_blk _)
      rw [eq_comp (L.mem _) (L.mem_blk (root x))]
      exact mem_comp.2 ha.reachable
  · exact hxe x e'
  · rw [SimpleGraph.adj_comm, hxe, SimpleGraph.adj_comm]
  · rw [rule_inr_inr]
    obtain ⟨h1, h2⟩ := L.epos_spec e
    constructor
    · intro hne
      by_cases hb : L.eblk e = L.eblk e'
      · refine Or.inr fun he => hne (Subtype.ext ?_)
        change L.epos e = L.epos e' at he
        rw [h2, (L.epos_spec e').2, hb, he]
      · exact Or.inl hb
    · rintro h3 rfl
      exact (joinGraph c).irrefl h3

/-- **A tight rule system is a blown-up join of path blocks.** -/
theorem exists_iso_join {n : ι → Fin 4 → ℕ}
    (hn : ∀ b (a : Fin 4), a.val ≤ c b →
      n b a = #(univ.filter fun x => root x = v b a ∧ missPos S (c b) (v b) x = ends (c b) a)) :
    Nonempty (ruleGraph T root S ≃g blow (joinGraph c) (joinWeight c n)) := by
  refine nonempty_iso_blow _ (L.cellOf ht h) (L.adj_cellOf ht h) ?_
  have hl : ∀ (b : ι) (y : Fin 4 × Finset (Fin 3)) (hy : Sum.inl y ∈ cells (c b)),
      (univ.filter fun z => L.cellOf ht h z = ⟨b, Sum.inl y, hy⟩)
        = (univ.filter fun x => root x = v b y.1 ∧ missPos S (c b) (v b) x = y.2).map
          ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro b y hy
    have ha := mem_cells_inl (L.le b) hy
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hz
      rcases z with x | e
      · refine ⟨x, ?_, rfl⟩
        have h1 : L.blk (root x) = b := congrArg Sigma.fst hz
        subst h1
        have h2 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hz).2)
        simp only [Sum.inl.injEq] at h2
        rw [← h2]
        exact ⟨(L.pos_spec _).2.symm, rfl⟩
      · have h1 : L.eblk e = b := congrArg Sigma.fst hz
        subst h1
        have h2 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hz).2)
        simp at h2
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      obtain ⟨h3, h4⟩ := (L.root_iff ha).2 h1
      refine joinCell_ext h3 ?_
      change Sum.inl (L.pos (root x), missPos S (c (L.blk (root x))) (v (L.blk (root x))) x)
        = Sum.inl y
      rw [h3, h4, h2]
  rintro ⟨b, y | e, hy⟩
  · have ha := mem_cells_inl (L.le b) hy
    refine (congrArg card (by congr)).trans ((congrArg card (hl b y hy)).trans ?_)
    rw [card_map]
    rcases mem_cells_cases hy with h1 | h1
    · obtain ⟨a, B⟩ := y
      simp only at h1 ha
      subst h1
      rw [← hn b a ha]; simp [joinWeight]
    · obtain ⟨x, hx, hu⟩ := mark_unique ht h (L.mem b) (L.path b) (L.le b) (L.oriented b) h1
      have h2 : (univ.filter fun x => root x = v b y.1 ∧ missPos S (c b) (v b) x = y.2) = {x} := by
        ext x'
        rw [mem_filter, mem_singleton]
        exact ⟨fun h => hu x' h.2, fun h => h ▸ ⟨mem_univ _, hx⟩⟩
      rw [h2, card_singleton]
      have h3 := marks_ne (L.le b) h1
      simp [joinWeight, h3]
  · have he := mem_cells_inr.1 hy
    have h1 : (univ.filter fun z => L.cellOf ht h z = ⟨b, Sum.inr e, hy⟩)
        = {Sum.inr ⟨edgeAt (v b) e, (L.path b).edge_mem he⟩} := by
      ext z
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, hz⟩
        rcases z with x | e'
        · have h1 : L.blk (root x) = b := congrArg Sigma.fst hz
          subst h1
          have h2 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hz).2)
          simp at h2
        · have h1 : L.eblk e' = b := congrArg Sigma.fst hz
          subst h1
          have h2 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hz).2)
          simp only [Sum.inr.injEq] at h2
          rw [Sum.inr.injEq]
          refine Subtype.ext ?_
          exact (L.epos_spec e').2.trans (congrArg (fun a : Fin 3 => edgeAt (v (L.eblk e')) a) h2)
      · rintro rfl
        obtain ⟨h3, h4⟩ := (L.edge_iff (e := ⟨_, (L.path b).edge_mem he⟩) he).2 rfl
        exact ⟨mem_univ _, joinCell_ext h3 (congrArg Sum.inr h4)⟩
    refine (congrArg card (by congr)).trans ((congrArg card h1).trans ?_)
    simp [joinWeight]

end Layout

end ChromaticTuranSecondLayer
