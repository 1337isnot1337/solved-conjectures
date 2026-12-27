import Conjectures.KVWXColorability.Expansion

/-!
# Tree classes

The pieces of a configuration are the maximal blocks of `S` and the selected block occurrences.
They partition the test vertices into classes. `IsTreeCls` asks a class `J` to be a *tree*, that
is `∑ (|vis p| - 1) ≤ |J| - 1` over the pieces in it (connectivity gives the reverse inequality),
and to have at most `T + 1` vertices. Such a class is a component of the test graph, uses no hidden
vertex, and its pieces are exactly the maximal blocks of that component.
-/

open Finset SimpleGraph

namespace KVWXColorability

variable {n : ℕ}

abbrev Piece (n : ℕ) := Option (Fin n) × Finset (Sym2 (Fin n))

noncomputable def pieces (κ : Config n) : Finset (Piece n) :=
  (maxBlocks κ.1).image (fun M => (none, M)) ∪ (occ κ.2).image (fun p => (some p.1, p.2))

/-- The test vertices of a piece. -/
def vis (F : Finset (Sym2 (Fin n))) (p : Piece n) : Finset (Fin n) := verts p.2 ∩ verts F

lemma mem_occ {𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))} {i : Fin n}
    {B : Finset (Sym2 (Fin n))} : (i, B) ∈ occ 𝓑 ↔ B ∈ 𝓑 i := by
  simp [occ]

lemma mem_pieces_none {κ : Config n} {M : Finset (Sym2 (Fin n))} :
    (none, M) ∈ pieces κ ↔ M ∈ maxBlocks κ.1 := by
  simp [pieces]

lemma mem_pieces_some {κ : Config n} {i : Fin n} {B : Finset (Sym2 (Fin n))} :
    (some i, B) ∈ pieces κ ↔ B ∈ κ.2 i := by
  simp only [pieces, mem_union, mem_image, Prod.mk.injEq, reduceCtorEq, false_and, and_false,
    exists_false, false_or, Option.some.injEq]
  exact ⟨fun ⟨p, hp, h1, h2⟩ => by
    subst h1 h2
    exact mem_occ.1 hp, fun h => ⟨(i, B), mem_occ.2 h, rfl, rfl⟩⟩

/-- Two test vertices are linked if a piece contains both. -/
def link (F : Finset (Sym2 (Fin n))) (κ : Config n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ p ∈ pieces κ, x ∈ vis F p ∧ y ∈ vis F p
  symm := ⟨fun _ _ ⟨h, p, hp, hx, hy⟩ => ⟨h.symm, p, hp, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The class of `v`. -/
noncomputable def cls (F : Finset (Sym2 (Fin n))) (κ : Config n) (v : Fin n) : Finset (Fin n) := by
  classical exact (verts F).filter (fun w => (link F κ).Reachable v w)

lemma mem_cls {F : Finset (Sym2 (Fin n))} {κ : Config n} {v w : Fin n} :
    w ∈ cls F κ v ↔ w ∈ verts F ∧ (link F κ).Reachable v w := by
  classical simp [cls]

/-- The pieces inside `J`. -/
noncomputable def pcs (F : Finset (Sym2 (Fin n))) (κ : Config n) (J : Finset (Fin n)) :
    Finset (Piece n) :=
  (pieces κ).filter (fun p => vis F p ⊆ J)

structure IsTreeCls (T : ℕ) (F : Finset (Sym2 (Fin n))) (κ : Config n) (J : Finset (Fin n)) :
    Prop where
  cls : ∃ v ∈ verts F, cls F κ v = J
  tree : ∑ p ∈ pcs F κ J, ((vis F p).card - 1) + 1 ≤ J.card
  small : J.card ≤ T + 1

noncomputable def trees (T : ℕ) (F : Finset (Sym2 (Fin n))) (κ : Config n) :
    Finset (Finset (Fin n)) := by
  classical exact (verts F).powerset.filter (IsTreeCls T F κ)

lemma cls_subset (F : Finset (Sym2 (Fin n))) (κ : Config n) (v : Fin n) :
    cls F κ v ⊆ verts F := fun _ h => (mem_cls.1 h).1

lemma mem_trees {T : ℕ} {F : Finset (Sym2 (Fin n))} {κ : Config n} {J : Finset (Fin n)} :
    J ∈ trees T F κ ↔ IsTreeCls T F κ J := by
  classical
  simp only [trees, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h
  obtain ⟨v, _, rfl⟩ := h.cls
  exact cls_subset F κ v

/-- The test edges inside `J`. -/
def inE (F : Finset (Sym2 (Fin n))) (J : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  F.filter (fun e => ∀ v ∈ e, v ∈ J)

/-- The test edges avoiding `J`. -/
def outE (F : Finset (Sym2 (Fin n))) (J : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  F.filter (fun e => ∀ v ∈ e, v ∉ J)

/-- A connected component of the test graph. -/
structure IsComp (F : Finset (Sym2 (Fin n))) (J : Finset (Fin n)) : Prop where
  sub : J ⊆ verts F
  nonempty : J.Nonempty
  closed : ∀ e ∈ F, ∀ v ∈ e, v ∈ J → ∀ w ∈ e, w ∈ J
  conn : ConnOn (inE F J) J

lemma IsComp.union {F : Finset (Sym2 (Fin n))} {J : Finset (Fin n)} (h : IsComp F J) :
    inE F J ∪ outE F J = F := by
  refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) fun e he => ?_
  by_cases hm : ∃ v ∈ e, v ∈ J
  · obtain ⟨v, hv, hvJ⟩ := hm
    exact mem_union_left _ (mem_filter.2 ⟨he, h.closed e he v hv hvJ⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨he, fun v hv hvJ => hm ⟨v, hv, hvJ⟩⟩)

lemma IsComp.verts_in {F : Finset (Sym2 (Fin n))} {J : Finset (Fin n)} (h : IsComp F J) :
    verts (inE F J) = J := by
  refine Subset.antisymm (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨e, he, hve⟩ := mem_verts.1 hv
    exact (mem_filter.1 he).2 v hve
  · obtain ⟨e, he, hve⟩ := mem_verts.1 (h.sub hv)
    exact mem_verts.2 ⟨e, mem_filter.2 ⟨he, h.closed e he v hve hv⟩, hve⟩

lemma IsComp.verts_out {F : Finset (Sym2 (Fin n))} {J : Finset (Fin n)} (h : IsComp F J) :
    verts (outE F J) = verts F \ J := by
  ext v
  rw [mem_sdiff]
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := mem_verts.1 hv
    exact ⟨mem_verts.2 ⟨e, (mem_filter.1 he).1, hve⟩, (mem_filter.1 he).2 v hve⟩
  · rintro ⟨hv, hvJ⟩
    obtain ⟨e, he, hve⟩ := mem_verts.1 hv
    refine mem_verts.2 ⟨e, mem_filter.2 ⟨he, fun w hw hwJ => ?_⟩, hve⟩
    exact hvJ (h.closed e he w hw hwJ v hve)

section ValidFacts

variable {T : ℕ} {F : Finset (Sym2 (Fin n))} {κ : Config n}
  (hF : ∀ e ∈ F, ¬ e.IsDiag) (hκ : Valid T F κ)
include hF hκ

lemma Valid.piece_block {p : Piece n} (hp : p ∈ pieces κ) :
    IsBlock p.2 ∧ 2 ≤ (vis F p).card := by
  obtain ⟨o, B⟩ := p
  cases o with
  | none =>
    rw [mem_pieces_none, mem_maxBlocks] at hp
    refine ⟨hp.2.1, ?_⟩
    have : verts B ⊆ verts F := verts_mono (hp.1.trans hκ.S_sub)
    rw [vis, inter_eq_left.2 this]
    exact hp.2.1.two_le
  | some i =>
    rw [mem_pieces_some] at hp
    have hb := (hκ.coll i).block B hp
    refine ⟨hb, ?_⟩
    have hr : (roots i (κ.2 i)).Nonempty := by
      have h1 : ({B} : Finset (Finset (Sym2 (Fin n)))) ⊆ κ.2 i := singleton_subset_iff.2 hp
      have h2 : IsColl T i {B} := by
        refine ⟨fun B' h => (hκ.coll i).block B' (h1 h), fun B' h => (hκ.coll i).root B' (h1 h),
          fun B' h B'' h' => (hκ.coll i).inter B' (h1 h) B'' (h1 h'),
          (sum_le_sum_of_subset h1).trans (hκ.coll i).size⟩
      have h3 := h2.roots_nonempty (singleton_nonempty _)
      obtain ⟨j, hj⟩ := h3
      refine ⟨j, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      exact biUnion_subset_biUnion_of_subset_left _ h1 (mem_filter.1 hj).2
    -- a root edge of `B` itself
    obtain ⟨w, hw, hwi⟩ := exists_mem_ne (Nat.lt_of_succ_le hb.two_le) i
    obtain ⟨q⟩ := hb.conn i ((hκ.coll i).root B hp) w hw
    cases q with
    | nil => exact absurd rfl hwi
    | @cons _ c _ hadj q =>
      rw [fromEdgeSet_adj] at hadj
      have he : s(i, c) ∈ B := mem_coe.1 hadj.1
      have heF := (hκ.root_mem i _ (mem_biUnion.2 ⟨B, hp, he⟩) (Sym2.mem_mk_left _ _)).1
      have h1 : verts {s(i, c)} ⊆ vis F (some i, B) :=
        subset_inter (verts_mono (singleton_subset_iff.2 he))
          (verts_mono (singleton_subset_iff.2 heF))
      exact (two_le_card_verts (singleton_nonempty _) (fun e h => by
        rw [mem_singleton] at h; rw [h]; exact hF _ heF)).trans (card_le_card h1)

lemma Valid.cover {e : Sym2 (Fin n)} (he : e ∈ F) : ∃ p ∈ pieces κ, e ∈ p.2 := by
  by_cases hS : e ∈ κ.1
  · have hb : IsBlock ({e} : Finset (Sym2 (Fin n))) := by
      have hd := hF e he
      induction e using Sym2.ind with
      | _ a b => exact isBlock_singleton (by simpa using hd)
    obtain ⟨M, hM, h⟩ := exists_maxBlock (singleton_subset_iff.2 hS) hb
    exact ⟨(none, M), mem_pieces_none.2 hM, h (mem_singleton_self _)⟩
  have : e ∈ rootEdges κ.2 ∨ occE κ.2 e ≠ 0 := by
    by_contra hc
    rw [not_or, not_not] at hc
    have h := hκ.even e
    rw [parity, hc.2, add_zero, ite_eq_left (show e ∈ bg F κ.1 κ.2 from
      mem_sdiff.2 ⟨mem_sdiff.2 ⟨he, hS⟩, hc.1⟩)] at h
    exact Nat.not_even_one h
  rcases this with h | h
  · obtain ⟨i, hi, _⟩ := mem_rootEdges.1 h
    obtain ⟨B, hB, heB⟩ := mem_biUnion.1 hi
    exact ⟨(some i, B), mem_pieces_some.2 hB, heB⟩
  · obtain ⟨⟨i, B⟩, hp⟩ := card_ne_zero.1 h
    obtain ⟨h1, h2, _⟩ := mem_filter.1 hp
    exact ⟨(some i, B), mem_pieces_some.2 (mem_occ.1 h1), h2⟩

omit hF in
/-- An edge of a block, not of `F`, used by an occurrence, is used by a second one. -/
lemma Valid.second {i : Fin n} {B : Finset (Sym2 (Fin n))} (hB : B ∈ κ.2 i)
    {e : Sym2 (Fin n)} (he : e ∈ B) (hie : i ∉ e) (heF : e ∉ F) :
    ∃ i' B', B' ∈ κ.2 i' ∧ e ∈ B' ∧ ((some i', B') : Piece n) ≠ (some i, B) := by
  have hocc : 1 < occE κ.2 e := by
    have h1 : 0 < occE κ.2 e :=
      card_pos.2 ⟨(i, B), mem_filter.2 ⟨mem_occ.2 hB, he, hie⟩⟩
    have h2 := hκ.even e
    rw [parity, ite_eq_right (show e ∉ bg F κ.1 κ.2 from
      fun h => heF (mem_sdiff.1 (mem_sdiff.1 h).1).1), zero_add] at h2
    obtain ⟨k, hk⟩ := h2
    omega
  obtain ⟨⟨i', B'⟩, h, hne⟩ := exists_mem_ne hocc (i, B)
  obtain ⟨h1, h2, _⟩ := mem_filter.1 h
  refine ⟨i', B', mem_occ.1 h1, h2, fun hc => hne ?_⟩
  obtain ⟨h3, h4⟩ := Prod.mk.inj hc
  rw [Option.some.inj h3, h4]

omit hF hκ in
lemma vis_subset_cls {p : Piece n} (hp : p ∈ pieces κ) {v : Fin n} (hv : v ∈ vis F p) :
    vis F p ⊆ cls F κ v := by
  intro w hw
  refine mem_cls.2 ⟨(mem_inter.1 hw).2, ?_⟩
  by_cases h : v = w
  · rw [h]
  · exact Adj.reachable (show (link F κ).Adj v w from ⟨h, p, hp, hv, hw⟩)

omit hF hκ in
lemma mem_pcs_of_meet {v w : Fin n} {p : Piece n} (hp : p ∈ pieces κ) (hw : w ∈ vis F p)
    (hwJ : w ∈ cls F κ v) : p ∈ pcs F κ (cls F κ v) := by
  refine mem_filter.2 ⟨hp, fun u hu => ?_⟩
  have h1 := mem_cls.1 (vis_subset_cls hp hw hu)
  exact mem_cls.2 ⟨h1.1, (mem_cls.1 hwJ).2.trans h1.2⟩

lemma Valid.biUnion_pcs (v : Fin n) : (pcs F κ (cls F κ v)).biUnion (vis F) = cls F κ v := by
  refine Subset.antisymm (biUnion_subset.2 fun p hp => (mem_filter.1 hp).2) fun w hw => ?_
  obtain ⟨e, he, hwe⟩ := mem_verts.1 (mem_cls.1 hw).1
  obtain ⟨p, hp, hep⟩ := hκ.cover hF he
  have hwp : w ∈ vis F p :=
    mem_inter.2 ⟨mem_verts.2 ⟨e, hep, hwe⟩, mem_verts.2 ⟨e, he, hwe⟩⟩
  exact mem_biUnion.2 ⟨p, mem_pcs_of_meet hp hwp hw, hwp⟩

lemma Valid.hconn (v : Fin n) : HConn (vis F) (pcs F κ (cls F κ v)) := by
  intro S hS ⟨u, hu⟩
  rw [hκ.biUnion_pcs hF] at hu ⊢
  obtain ⟨huJ, huS⟩ := mem_inter.1 hu
  intro w hw
  have huw : (link F κ).Reachable u w := (mem_cls.1 huJ).2.symm.trans (mem_cls.1 hw).2
  have key : ∀ a b, (link F κ).Walk a b → a ∈ S → a ∈ cls F κ v → b ∈ S := by
    intro a b q
    induction q with
    | nil => exact fun h _ => h
    | @cons a c b hadj q ih =>
      intro haS haJ
      obtain ⟨_, p, hp, ha, hc⟩ := hadj
      have hpc := mem_pcs_of_meet hp ha haJ
      exact ih (hS p hpc ⟨a, mem_inter.2 ⟨ha, haS⟩⟩ hc) ((mem_filter.1 hpc).2 hc)
  obtain ⟨q⟩ := huw
  exact key u w q huS huJ

section Tree

variable {v : Fin n}
  (htree : ∑ p ∈ pcs F κ (cls F κ v), ((vis F p).card - 1) + 1 ≤ (cls F κ v).card)
include htree

lemma Valid.forest : HForest (vis F) (pcs F κ (cls F κ v)) := by
  refine HForest.of_conn (hκ.hconn hF v) (fun p hp => ?_) (by rwa [hκ.biUnion_pcs hF])
  exact card_pos.1 (Nat.zero_lt_two.trans_le (hκ.piece_block hF (mem_filter.1 hp).1).2)

/-- A tree class uses no hidden vertex. -/
lemma Valid.no_hidden {i : Fin n} {B : Finset (Sym2 (Fin n))}
    (hp : (some i, B) ∈ pcs F κ (cls F κ v)) : verts B ⊆ verts F := by
  classical
  set J := cls F κ v with hJ
  set H : Piece n → Finset (Fin n) := fun p =>
    (vis F p).filter (fun w => ∃ y, y ∉ verts F ∧ s(w, y) ∈ p.2) with hH
  set Q := (pcs F κ J).filter (fun p => p.1 ≠ none ∧ ¬ verts p.2 ⊆ verts F) with hQ
  by_contra hh
  have hpQ : (some i, B) ∈ Q := mem_filter.2 ⟨hp, Option.some_ne_none _, hh⟩
  -- the first test vertex on a walk from a hidden vertex
  have first : ∀ (E : Finset (Sym2 (Fin n))) (a b : Fin n),
      (fromEdgeSet (E : Set (Sym2 (Fin n)))).Walk a b → a ∉ verts F → b ∈ verts F →
      ∃ w ∈ verts F, ∃ y ∉ verts F, s(w, y) ∈ E := by
    intro E a b q
    induction q with
    | nil => exact fun h1 h2 => absurd h2 h1
    | @cons a c b hadj q ih =>
      intro ha hb
      rw [fromEdgeSet_adj] at hadj
      by_cases hc : c ∈ verts F
      · exact ⟨c, hc, a, ha, Sym2.eq_swap ▸ mem_coe.1 hadj.1⟩
      · exact ih hc hb
  have hroot : ∀ (i : Fin n) (B : Finset (Sym2 (Fin n))), B ∈ κ.2 i → ∀ w y, y ∉ verts F →
      s(w, y) ∈ B → w ∈ verts F → i ∈ verts F ∧ w ≠ i ∧ y ≠ i := by
    intro i B hB w y hy he hw
    have hb := (hκ.coll i).block B hB
    have hiF : i ∈ verts F := by
      have := hκ.piece_block hF (mem_pieces_some.2 hB)
      -- the root has a root edge in `F`
      obtain ⟨u, hu, hui⟩ := exists_mem_ne (Nat.lt_of_succ_le hb.two_le) i
      obtain ⟨q⟩ := hb.conn i ((hκ.coll i).root B hB) u hu
      cases q with
      | nil => exact absurd rfl hui
      | @cons _ c _ hadj q =>
        rw [fromEdgeSet_adj] at hadj
        have h1 := (hκ.root_mem i s(i, c) (mem_biUnion.2 ⟨B, hB, mem_coe.1 hadj.1⟩)
          (Sym2.mem_mk_left _ _)).1
        exact mem_verts.2 ⟨_, h1, Sym2.mem_mk_left _ _⟩
    refine ⟨hiF, fun h => ?_, fun h => hy (h ▸ hiF)⟩
    have h1 := (hκ.root_mem i s(w, y) (mem_biUnion.2 ⟨B, hB, he⟩) (h ▸ Sym2.mem_mk_left _ _)).1
    exact hy (mem_verts.2 ⟨_, h1, Sym2.mem_mk_right _ _⟩)
  have hQ2 : ∀ p ∈ Q, 2 ≤ (H p).card := by
    rintro ⟨o, B⟩ h
    obtain ⟨hpc, ho, hhid⟩ := mem_filter.1 h
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ho
    have hB := mem_pieces_some.1 (mem_filter.1 hpc).1
    have hb := (hκ.coll i).block B hB
    obtain ⟨y, hyB, hy⟩ := not_subset.1 hhid
    have hiB := (hκ.coll i).root B hB
    have hiF : i ∈ verts F := by
      have h2 := (hκ.piece_block hF (mem_filter.1 hpc).1).2
      obtain ⟨u, hu, hui⟩ := exists_mem_ne (Nat.lt_of_succ_le hb.two_le) i
      obtain ⟨q⟩ := hb.conn i hiB u hu
      cases q with
      | nil => exact absurd rfl hui
      | @cons _ c _ hadj q =>
        rw [fromEdgeSet_adj] at hadj
        have h1 := (hκ.root_mem i s(i, c) (mem_biUnion.2 ⟨B, hB, mem_coe.1 hadj.1⟩)
          (Sym2.mem_mk_left _ _)).1
        exact mem_verts.2 ⟨_, h1, Sym2.mem_mk_left _ _⟩
    obtain ⟨q⟩ := hb.conn y hyB i hiB
    obtain ⟨w, hw, y1, hy1, he1⟩ := first _ _ _ q hy hiF
    have hwi := (hroot i B hB w y1 hy1 he1 hw).2.1
    have hy1B : y1 ∈ verts B := mem_verts.2 ⟨_, he1, Sym2.mem_mk_right _ _⟩
    have hy1w : y1 ≠ w := fun h => hy1 (h ▸ hw)
    obtain ⟨q'⟩ := hb.conn_del w y1 (mem_erase.2 ⟨hy1w, hy1B⟩) i (mem_erase.2 ⟨hwi.symm, hiB⟩)
    obtain ⟨w', hw', y2, hy2, he2⟩ := first _ _ _ q' hy1 hiF
    obtain ⟨he2B, hwe⟩ := mem_filter.1 he2
    have hww : w' ≠ w := fun h => hwe (h ▸ Sym2.mem_mk_left _ _)
    refine one_lt_card.2 ⟨w', mem_filter.2 ⟨?_, y2, hy2, he2B⟩, w,
      mem_filter.2 ⟨?_, y1, hy1, he1⟩, hww⟩
    · exact mem_inter.2 ⟨mem_verts.2 ⟨_, he2B, Sym2.mem_mk_left _ _⟩, hw'⟩
    · exact mem_inter.2 ⟨mem_verts.2 ⟨_, he1, Sym2.mem_mk_left _ _⟩, hw⟩
  have hfor : HForest H Q :=
    ((hκ.forest hF htree).mono (filter_subset _ _)).shrink (fun _ _ => filter_subset _ _)
      (fun p hp => card_pos.1 (Nat.zero_lt_two.trans_le (hQ2 p hp)))
  refine hfor.not_twice ⟨_, hpQ⟩ hQ2 (fun w hw => ?_)
  obtain ⟨⟨o, B1⟩, h1, hw1⟩ := mem_biUnion.1 hw
  obtain ⟨hpc, ho, _⟩ := mem_filter.1 h1
  obtain ⟨i1, rfl⟩ := Option.ne_none_iff_exists'.1 ho
  have hB1 := mem_pieces_some.1 (mem_filter.1 hpc).1
  obtain ⟨hwv, y, hy, he⟩ := mem_filter.1 hw1
  have hwF := (mem_inter.1 hwv).2
  obtain ⟨_, hwi, hyi⟩ := hroot i1 B1 hB1 w y hy he hwF
  have hie : i1 ∉ (s(w, y) : Sym2 (Fin n)) := by
    rw [Sym2.mem_iff, not_or]; exact ⟨hwi.symm, hyi.symm⟩
  have heF : s(w, y) ∉ F := fun h => hy (mem_verts.2 ⟨_, h, Sym2.mem_mk_right _ _⟩)
  obtain ⟨i2, B2, hB2, he2, hne⟩ := hκ.second hB1 he hie heF
  have hwv2 : w ∈ vis F (some i2, B2) :=
    mem_inter.2 ⟨mem_verts.2 ⟨_, he2, Sym2.mem_mk_left _ _⟩, hwF⟩
  have hpc2 : (some i2, B2) ∈ pcs F κ J :=
    mem_pcs_of_meet (mem_pieces_some.2 hB2) hwv2 ((mem_filter.1 hpc).2 hwv)
  have hQ2' : (some i2, B2) ∈ Q := by
    refine mem_filter.2 ⟨hpc2, Option.some_ne_none _, fun h => hy (h ?_)⟩
    exact mem_verts.2 ⟨_, he2, Sym2.mem_mk_right _ _⟩
  refine one_lt_card.2 ⟨(some i2, B2), mem_filter.2 ⟨hQ2', mem_filter.2 ⟨hwv2, y, hy, he2⟩⟩,
    (some i1, B1), mem_filter.2 ⟨h1, hw1⟩, hne⟩

/-- The edges of the pieces of a tree class are test edges inside the class. -/
lemma Valid.piece_sub {p : Piece n} (hp : p ∈ pcs F κ (cls F κ v)) :
    p.2 ⊆ inE F (cls F κ v) ∧ vis F p = verts p.2 := by
  set J := cls F κ v with hJ
  obtain ⟨hpp, hsub⟩ := mem_filter.1 hp
  have hver : verts p.2 ⊆ verts F := by
    obtain ⟨o, B⟩ := p
    cases o with
    | none =>
      rw [mem_pieces_none, mem_maxBlocks] at hpp
      exact verts_mono (hpp.1.trans hκ.S_sub)
    | some i => exact hκ.no_hidden hF htree hp
  have hvis : vis F p = verts p.2 := inter_eq_left.2 hver
  refine ⟨fun e he => mem_filter.2 ⟨?_, fun w hw => hsub (by
    rw [hvis]; exact mem_verts.2 ⟨e, he, hw⟩)⟩, hvis⟩
  obtain ⟨o, B⟩ := p
  cases o with
  | none =>
    rw [mem_pieces_none, mem_maxBlocks] at hpp
    exact hκ.S_sub (hpp.1 he)
  | some i =>
    have hB := mem_pieces_some.1 hpp
    by_contra heF
    have hie : i ∉ e := fun h => heF (hκ.root_mem i e (mem_biUnion.2 ⟨B, hB, he⟩) h).1
    obtain ⟨i2, B2, hB2, he2, hne⟩ := hκ.second hB he hie heF
    have h1 : verts {e} ⊆ vis F (some i, B) := by
      rw [hvis]; exact verts_mono (singleton_subset_iff.2 he)
    have h2 : verts {e} ⊆ verts (B2) := verts_mono (singleton_subset_iff.2 he2)
    have hd : ¬ e.IsDiag := ((hκ.coll i).block B hB).not_diag e he
    have h3 := two_le_card_verts (singleton_nonempty e) (fun x hx => by
      rw [mem_singleton] at hx; rw [hx]; exact hd)
    obtain ⟨w, hw⟩ := card_pos.1 (Nat.zero_lt_two.trans_le h3)
    have hw1 := h1 hw
    have hw2 : w ∈ vis F (some i2, B2) := mem_inter.2 ⟨h2 hw, (mem_inter.1 hw1).2⟩
    have hpc2 : (some i2, B2) ∈ pcs F κ J :=
      mem_pcs_of_meet (mem_pieces_some.2 hB2) hw2 (hsub hw1)
    have hv2 : vis F (some i2, B2) = verts B2 :=
      inter_eq_left.2 (hκ.no_hidden hF htree hpc2)
    have h4 : verts {e} ⊆ vis F (some i, B) ∩ vis F (some i2, B2) :=
      subset_inter h1 (hv2 ▸ h2)
    have h5 := (hκ.forest hF htree).card_inter_le hp hpc2 hne.symm
      ⟨w, hw1⟩ ⟨w, hw2⟩
    have h6 := h3.trans (card_le_card h4)
    omega

lemma Valid.isComp (hv : v ∈ verts F) : IsComp F (cls F κ v) := by
  set J := cls F κ v with hJ
  have hclosed : ∀ e ∈ F, ∀ a ∈ e, a ∈ J → ∀ w ∈ e, w ∈ J := by
    intro e he a ha haJ w hw
    obtain ⟨p, hp, hep⟩ := hκ.cover hF he
    have hav : a ∈ vis F p :=
      mem_inter.2 ⟨mem_verts.2 ⟨e, hep, ha⟩, mem_verts.2 ⟨e, he, ha⟩⟩
    have hwv : w ∈ vis F p :=
      mem_inter.2 ⟨mem_verts.2 ⟨e, hep, hw⟩, mem_verts.2 ⟨e, he, hw⟩⟩
    exact (mem_filter.1 (mem_pcs_of_meet hp hav haJ)).2 hwv
  refine ⟨cls_subset F κ v, ⟨v, mem_cls.2 ⟨hv, .refl _⟩⟩, hclosed, fun a ha b hb => ?_⟩
  have key : ∀ a b, (link F κ).Walk a b → a ∈ J →
      (fromEdgeSet (inE F J : Set (Sym2 (Fin n)))).Reachable a b := by
    intro a b q
    induction q with
    | nil => exact fun _ => .refl _
    | @cons a c b hadj q ih =>
      intro haJ
      obtain ⟨_, p, hp, hap, hcp⟩ := hadj
      have hpc := mem_pcs_of_meet hp hap haJ
      have h1 := hκ.piece_sub hF htree hpc
      have hb := (hκ.piece_block hF hp).1
      refine Reachable.trans ?_ (ih ((mem_filter.1 hpc).2 hcp))
      exact (hb.conn a (h1.2 ▸ hap) c (h1.2 ▸ hcp)).mono
        (fromEdgeSet_mono (coe_subset.2 h1.1))
  obtain ⟨q⟩ := (mem_cls.1 ha).2.symm.trans (mem_cls.1 hb).2
  exact key a b q ha

/-- The pieces of a tree class are the maximal blocks of its component. -/
lemma Valid.pieces_eq_blocks :
    (∀ M ∈ maxBlocks (inE F (cls F κ v)), ∃ p ∈ pcs F κ (cls F κ v), p.2 = M) ∧
      (∀ p ∈ pcs F κ (cls F κ v), p.2 ∈ maxBlocks (inE F (cls F κ v))) ∧
      Set.InjOn Prod.snd (pcs F κ (cls F κ v) : Set (Piece n)) := by
  classical
  set J := cls F κ v with hJ
  have hinj : ∀ p ∈ pcs F κ J, ∀ p' ∈ pcs F κ J, p.2 ⊆ p'.2 → p = p' := by
    intro p hp p' hp' h
    by_contra hne
    have h1 := hκ.piece_sub hF htree hp
    have h2 := hκ.piece_sub hF htree hp'
    have hb := (hκ.piece_block hF (mem_filter.1 hp).1).1
    have h3 : verts p.2 ⊆ vis F p ∩ vis F p' := by
      rw [h1.2, h2.2]
      exact subset_inter (Subset.refl _) (verts_mono h)
    have h4 := (hκ.forest hF htree).card_inter_le hp hp' hne
      (by rw [h1.2]; exact card_pos.1 (Nat.zero_lt_two.trans_le hb.two_le))
      (card_pos.1 (Nat.zero_lt_two.trans_le (hκ.piece_block hF (mem_filter.1 hp').1).2))
    have := hb.two_le.trans (card_le_card h3)
    omega
  have hex : ∀ M ∈ maxBlocks (inE F J), ∃ p ∈ pcs F κ J, p.2 = M := by
    intro M hM
    obtain ⟨hMF, hMb, hMm⟩ := mem_maxBlocks.1 hM
    have hcov : ∀ e ∈ M, ∃ p ∈ pcs F κ J, e ∈ p.2 := by
      intro e he
      obtain ⟨heF, heJ⟩ := mem_filter.1 (hMF he)
      obtain ⟨p, hp, hep⟩ := hκ.cover hF heF
      have h2 := two_le_card_verts (singleton_nonempty e) (fun x hx => by
        rw [mem_singleton] at hx; rw [hx]; exact hF e heF)
      obtain ⟨w, hw⟩ := card_pos.1 (Nat.zero_lt_two.trans_le h2)
      obtain ⟨e', he', hwe⟩ := mem_verts.1 hw
      rw [mem_singleton] at he'
      subst he'
      have hwv : w ∈ vis F p :=
        mem_inter.2 ⟨mem_verts.2 ⟨_, hep, hwe⟩, mem_verts.2 ⟨_, heF, hwe⟩⟩
      exact ⟨p, mem_pcs_of_meet hp hwv (heJ w hwe), hep⟩
    obtain ⟨e0, he0⟩ := hMb.nonempty
    obtain ⟨p0, hp0, _⟩ := hcov e0 he0
    have : ∀ e, ∃ p : Piece n, e ∈ M → p ∈ pcs F κ J ∧ e ∈ p.2 := by
      intro e
      by_cases he : e ∈ M
      · obtain ⟨p, hp⟩ := hcov e he
        exact ⟨p, fun _ => hp⟩
      · exact ⟨p0, fun h => absurd h he⟩
    choose f hf using this
    have hsame := block_in_piece (hκ.forest hF htree) hMb f (fun e he => by
      refine ⟨(hf e he).1, fun w hw => ?_⟩
      rw [(hκ.piece_sub hF htree (hf e he).1).2]
      exact mem_verts.2 ⟨e, (hf e he).2, hw⟩)
    have hsub : M ⊆ (f e0).2 := fun e he => hsame e he e0 he0 ▸ (hf e he).2
    have h1 := (hf e0 he0).1
    exact ⟨f e0, h1, hMm _ (hκ.piece_sub hF htree h1).1
      (hκ.piece_block hF (mem_filter.1 h1).1).1 hsub⟩
  refine ⟨hex, fun p hp => ?_, fun p hp p' hp' h => hinj p hp p' hp' (h ▸ Subset.refl _)⟩
  obtain ⟨M, hM, h⟩ := exists_maxBlock (hκ.piece_sub hF htree hp).1
    (hκ.piece_block hF (mem_filter.1 hp).1).1
  obtain ⟨p', hp', rfl⟩ := hex M hM
  rw [hinj p hp p' hp' h]
  exact hM

end Tree

end ValidFacts

end KVWXColorability
