import Conjectures.EvenPathPackings.Basic
import Conjectures.EvenPathPackings.Levels
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The counterexample

The graph `chain k m`: hubs joined in a row by `m` parallel links each, where all links have length
two except those of the third block, which have length three. Every vertex has a level, and edges
join consecutive levels. This is the graph of the written proof with `A = 2` and `B = k - 4`.
-/

namespace EvenPathPackings

open SimpleGraph Finset

/-- The vertices: pairs of a level less than `2 * k` and a link number less than `m`. At a hub
level only the link number `0` is allowed, so there is one vertex. -/
abbrev Vtx (k m : ℕ) := {p : Fin (2 * k) × Fin m // Hub p.1 → (p.2 : ℕ) = 0}

variable {k m : ℕ}

/-- The level of a vertex. -/
def Vtx.level (v : Vtx k m) : ℕ := v.1.1

/-- The link number of a vertex. -/
def Vtx.link (v : Vtx k m) : ℕ := v.1.2

lemma Vtx.ext' {v w : Vtx k m} (h1 : v.level = w.level) (h2 : v.link = w.link) : v = w :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

lemma Vtx.link_hub (v : Vtx k m) (h : Hub v.level) : v.link = 0 := v.2 h

/-- The counterexample. Two vertices are adjacent if their levels are consecutive and they lie on
the same link, or one of them is a hub. -/
def chain (k m : ℕ) : SimpleGraph (Vtx k m) where
  Adj v w := (v.level + 1 = w.level ∨ w.level + 1 = v.level) ∧
    (v.link = w.link ∨ Hub v.level ∨ Hub w.level)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Or.symm⟩⟩
  loopless := ⟨fun _ h => by omega⟩

lemma chain_adj {v w : Vtx k m} : (chain k m).Adj v w ↔
    (v.level + 1 = w.level ∨ w.level + 1 = v.level) ∧
    (v.link = w.link ∨ Hub v.level ∨ Hub w.level) := Iff.rfl

/-- No two hubs are adjacent. -/
lemma chain_not_hub {v w : Vtx k m} (h : (chain k m).Adj v w) (hv : Hub v.level) :
    ¬ Hub w.level := by
  rcases h.1 with h | h
  · exact h ▸ hv.not_succ
  · exact fun hw => hw.not_succ (h ▸ hv)

/-- A vertex that is not a hub has at most one neighbour on each of the two adjacent levels. -/
lemma chain_unique {v w w' : Vtx k m} (h : (chain k m).Adj v w) (h' : (chain k m).Adj v w')
    (hv : ¬ Hub v.level) (hl : w.level = w'.level) : w = w' := by
  refine Vtx.ext' hl ?_
  by_cases hw : Hub w.level
  · rw [w.link_hub hw, w'.link_hub (hl ▸ hw)]
  · rw [← (h.2.resolve_right fun a => a.elim hv hw),
      ← (h'.2.resolve_right fun a => a.elim hv (hl ▸ hw))]

/-- The counterexample is bipartite. -/
theorem chain_isBipartite (k m : ℕ) : (chain k m).IsBipartite := by
  refine ⟨Coloring.mk (fun v => ⟨v.level % 2, Nat.mod_lt _ two_pos⟩) fun {v w} h e => ?_⟩
  have := congrArg Fin.val e
  have h1 := h.1
  simp only at this
  omega

/-- The levels along a path of length `2 * k` form a level sequence. -/
lemma levelSeq_of_path {l : List (Vtx k m)} (h : PathList (chain k m) (2 * k) l) :
    LevelSeq k (fun i => if hi : i < l.length then l[i].level else 0) := by
  have hlen := h.len
  have hadj := List.isChain_iff_getElem.mp h.chain
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i j hi hj => ?_⟩
  · rw [dite_eq_left (by omega)]
    exact l[i].1.1.2
  · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    have := (hadj i (by omega)).1
    omega
  · rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    intro e
    by_contra hn
    have := chain_unique (hadj i (by omega)).symm (hadj (i + 1) (by omega)) hn e
    rw [h.nodup.getElem_inj_iff] at this
    omega
  · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    intro e hh
    refine (h.nodup.getElem_inj_iff (hi := by omega) (hj := by omega)).mp (Vtx.ext' e ?_)
    rw [Vtx.link_hub _ hh, Vtx.link_hub _ (e ▸ hh)]

/-- The first and the last hub. -/
def IsExtreme (v : Vtx k m) : Prop := v.level = 0 ∨ v.level = 2 * k - 1

/-- **Claim in the proof of Theorem 1**: exactly one end of a path of length `2 * k` is the first
or the last hub. -/
lemma chain_ends (hk : 6 ≤ k) {l : List (Vtx k m)} (h : PathList (chain k m) (2 * k) l)
    (h0 : 0 < l.length) :
    (IsExtreme l[0] ∧ ¬ IsExtreme l[l.length - 1]) ∨
      (IsExtreme l[l.length - 1] ∧ ¬ IsExtreme l[0]) := by
  have hlen := h.len
  have := (levelSeq_of_path h).ends hk
  simp only [dite_eq_left, hlen, Nat.lt_succ_self] at this
  simp only [IsExtreme, hlen, Nat.add_sub_cancel, not_or]
  exact this

open Classical in
/-- A path uses at most two link numbers at the level `L`, where the levels `5` and `6` are
identified. -/
lemma card_links_le (hk : 6 ≤ k) {l : List (Vtx k m)} (h : PathList (chain k m) (2 * k) l) (L : ℕ)
    (hL : L < 2 * k) :
    (((l.toFinset.filter fun v => block v.level = L)).image Vtx.link).card ≤ 2 := by
  have hlen := h.len
  obtain ⟨a, b, ha, hb, hab⟩ := (levelSeq_of_path h).two_positions hk L hL
  refine (card_le_card (t := {l[a].link, l[b].link}) ?_).trans card_le_two
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  obtain ⟨hv, hb'⟩ := mem_filter.mp hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
  have := hab i (by omega) (by rw [dite_eq_left hi]; exact hb')
  rcases this with rfl | rfl <;> simp

/-- A maximal family of paths of length `2 * k` in `chain k m` has at least `(m - 1) / 2` members.
Here a family is maximal if every path of length `2 * k` has an edge in common with a member. -/
theorem chain_card (hk : 6 ≤ k) {ι : Type*} (T : Finset ι) (l : ι → List (Vtx k m))
    (hl : ∀ i ∈ T, PathList (chain k m) (2 * k) (l i))
    (hmax : ∀ q, PathList (chain k m) (2 * k) q → ∃ i ∈ T, ∃ e ∈ listEdges q, e ∈ listEdges (l i)) :
    m ≤ 2 * T.card + 1 := by
  classical
  by_contra hm
  push Not at hm
  -- the link numbers used at a level, where the levels `5` and `6` are identified
  let U : ℕ → Finset ℕ := fun L =>
    T.biUnion fun i => ((l i).toFinset.filter fun v => block v.level = L).image Vtx.link
  have hU : ∀ L < 2 * k, (U L).card ≤ 2 * T.card := fun L hL =>
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun i hi => card_links_le hk (hl i hi) L hL).trans
      (by simp [mul_comm]))
  have hfree : ∀ L, ∃ a b, L < 2 * k → a < m ∧ b < m ∧ a ≠ b ∧ a ∉ U L ∧ b ∉ U L := by
    intro L
    by_cases hL : L < 2 * k
    · have : 1 < (range m \ U L).card := by
        have := le_card_sdiff (U L) (range m)
        have := hU L hL
        rw [card_range] at *
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp this
      simp only [mem_sdiff, mem_range] at ha hb
      exact ⟨a, b, fun _ => ⟨ha.1, hb.1, hab, ha.2, hb.2⟩⟩
    · exact ⟨0, 0, fun h => absurd h hL⟩
  choose a b hab using hfree
  have hblock : ∀ L < 2 * k, block L < 2 * k := fun L hL => by unfold block; split_ifs <;> omega
  -- the vertices of the new path
  let w : ℕ → Vtx k m := fun L => if hL : L < 2 * k then
    ⟨(⟨L, hL⟩, if Hub L then ⟨0, by omega⟩ else ⟨a (block L), (hab _ (hblock L hL)).1⟩), fun h => by
      simp only at h; simp only [ite_eq_left h]⟩ else ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), fun _ => rfl⟩
  have h1 : block 1 = 1 := rfl
  let w' : Vtx k m := ⟨(⟨1, by omega⟩, ⟨b 1, (hab 1 (by omega)).2.1⟩), fun h => by
    simp only [Hub] at h; omega⟩
  have wl : ∀ L < 2 * k, (w L).level = L := fun L hL => by simp [w, hL, Vtx.level]
  have wn : ∀ L < 2 * k, ¬ Hub L → (w L).link = a (block L) := fun L hL hn => by
    simp [w, hL, Vtx.link, hn]
  have adjw : ∀ L, L + 1 < 2 * k → (chain k m).Adj (w L) (w (L + 1)) := by
    intro L hL
    rw [chain_adj, wl L (by omega), wl (L + 1) hL]
    refine ⟨Or.inl rfl, ?_⟩
    by_cases h1 : Hub L
    · exact Or.inr (Or.inl h1)
    by_cases h2 : Hub (L + 1)
    · exact Or.inr (Or.inr h2)
    refine Or.inl ?_
    rw [wn L (by omega) h1, wn (L + 1) hL h2]
    have : L = 5 := by unfold Hub at h1 h2; omega
    subst this
    rfl
  have hq : PathList (chain k m) (2 * k) (w' :: (List.range (2 * k)).map w) := by
    refine ⟨?_, ?_, by simp⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_cons, List.length_map, List.length_range] at hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
        rw [chain_adj, wl 0 (by omega)]
        exact ⟨Or.inr rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        exact adjw i (by omega)
    · rw [List.nodup_cons]
      constructor
      · intro h
        obtain ⟨L, hL, e⟩ := List.mem_map.mp h
        have hL := List.mem_range.mp hL
        have : L = 1 := by rw [← wl L hL, e]; rfl
        subst this
        have e2 := wn 1 hL (by unfold Hub; omega)
        rw [e, h1] at e2
        exact (hab 1 hL).2.2.1 e2.symm
      · refine List.nodup_range.map_on fun x hx y hy e => ?_
        rw [← wl x (List.mem_range.mp hx), e, wl y (List.mem_range.mp hy)]
  -- its vertices that are not hubs lie on no path of the family
  have hout : ∀ v ∈ w' :: (List.range (2 * k)).map w, ¬ Hub v.level → ∀ i ∈ T, v ∉ l i := by
    intro v hv hn i hi hvi
    have hmem : v.link ∈ U (block v.level) := mem_biUnion.mpr ⟨i, hi, mem_image.mpr
      ⟨v, mem_filter.mpr ⟨List.mem_toFinset.mpr hvi, rfl⟩, rfl⟩⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hab 1 (by omega)).2.2.2.2 hmem
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hv
      have hL := List.mem_range.mp hL
      rw [wl L hL] at hn hmem
      rw [wn L hL hn] at hmem
      exact (hab _ (hblock L hL)).2.2.2.1 hmem
  obtain ⟨i, hi, e, he, hei⟩ := hmax _ hq
  induction e using Sym2.ind with
  | _ x y =>
    have hx := mem_of_mem_listEdges he
    have hy := mem_of_mem_listEdges hei
    by_cases hh : Hub x.level
    · exact hout y hx.2 (chain_not_hub (hq.adj he) hh) i hi hy.2
    · exact hout x hx.1 hh i hi hy.1

/-! ## Degeneracy and size -/

lemma chain_degenerateLE (k m : ℕ) : DegenerateLE (chain k m) 2 := by
  intro H hH
  by_cases hn : ∃ v ∈ H.verts, ¬ Hub v.level
  · obtain ⟨v, hv, hn⟩ := hn
    refine ⟨v, hv, ?_⟩
    have : (H.neighborSet v).ncard ≤ (({v.level + 1, v.level - 1} : Set ℕ)).ncard := by
      refine Set.ncard_le_ncard_of_injOn Vtx.level (fun w hw => ?_) (fun w hw w' hw' e => ?_)
        (Set.toFinite _)
      · have := (H.adj_sub hw).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · exact chain_unique (H.adj_sub hw) (H.adj_sub hw') hn e
    refine this.trans ((Set.ncard_insert_le _ _).trans ?_)
    rw [Set.ncard_singleton]
  · push Not at hn
    obtain ⟨v, hv⟩ := hH
    refine ⟨v, hv, ?_⟩
    have : H.neighborSet v = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      exact chain_not_hub (H.adj_sub hw) (hn v hv) (hn w (H.edge_vert hw.symm))
    simp [this]

/-- The counterexample has degeneracy exactly two. -/
theorem chain_degeneracy (hk : 6 ≤ k) (hm : 2 ≤ m) : degeneracy (chain k m) = 2 := by
  refine le_antisymm (degeneracy_le (chain_degenerateLE k m)) ?_
  by_contra hlt
  push Not at hlt
  let c : ℕ → Vtx k m := fun i =>
    if i = 0 then ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), fun _ => rfl⟩
    else if i = 2 then ⟨(⟨2, by omega⟩, ⟨0, by omega⟩), fun _ => rfl⟩
    else if i = 1 then ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), fun _ => rfl⟩
    else ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), fun h => by simp only [Hub] at h; omega⟩
  let H : (chain k m).Subgraph := (⊤ : (chain k m).Subgraph).induce {c 0, c 1, c 2, c 3}
  have key : ∀ x y z, x ∈ H.verts → y ∈ H.verts → z ∈ H.verts → (chain k m).Adj x y →
      (chain k m).Adj x z → y ≠ z → 2 ≤ (H.neighborSet x).ncard := by
    intro x y z hx hy hz h1 h2 hyz
    rw [← Set.ncard_pair hyz]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro t (rfl | rfl)
    · exact ⟨hx, hy, by simpa using h1⟩
    · exact ⟨hx, hz, by simpa using h2⟩
  have m0 : c 0 ∈ H.verts := by simp [H]
  have m1 : c 1 ∈ H.verts := by simp [H]
  have m2 : c 2 ∈ H.verts := by simp [H]
  have m3 : c 3 ∈ H.verts := by simp [H]
  have a01 : (chain k m).Adj (c 0) (c 1) := ⟨Or.inl rfl, Or.inl rfl⟩
  have a03 : (chain k m).Adj (c 0) (c 3) := ⟨Or.inl rfl, Or.inr (Or.inl (Or.inl rfl))⟩
  have a21 : (chain k m).Adj (c 2) (c 1) := ⟨Or.inr rfl, Or.inl rfl⟩
  have a23 : (chain k m).Adj (c 2) (c 3) := ⟨Or.inr rfl, Or.inr (Or.inl (Or.inr (Or.inl rfl)))⟩
  have n13 : c 1 ≠ c 3 := fun h => by simpa [c, Vtx.link] using congrArg Vtx.link h
  have n02 : c 0 ≠ c 2 := fun h => by simpa [c, Vtx.level] using congrArg Vtx.level h
  obtain ⟨v, hv, hd⟩ := degeneracy_spec (chain k m) H ⟨c 0, m0⟩
  have : 2 ≤ (H.neighborSet v).ncard := by
    have hv' : v = c 0 ∨ v = c 1 ∨ v = c 2 ∨ v = c 3 := by simpa [H] using hv
    rcases hv' with rfl | rfl | rfl | rfl
    · exact key _ _ _ m0 m1 m3 a01 a03 n13
    · exact key _ _ _ m1 m0 m2 a01.symm a21.symm n02
    · exact key _ _ _ m2 m1 m3 a21 a23 n13
    · exact key _ _ _ m3 m0 m2 a03.symm a23.symm n02
  omega

/-- The number of vertices of the counterexample. -/
theorem chain_card_vertices (hk : 6 ≤ k) (hm : 1 ≤ m) : Fintype.card (Vtx k m) = k * (m + 1) := by
  classical
  have e : Fintype.card (Vtx k m) = ∑ L ∈ range (2 * k), if Hub L then 1 else m := by
    rw [Finset.sum_range (fun L => if Hub L then 1 else m), Fintype.card_subtype,
      ← univ_product_univ, card_filter, sum_product]
    refine sum_congr rfl fun L _ => ?_
    split_ifs with h
    · simp only [h, forall_const]
      rw [← card_filter, card_eq_one]
      refine ⟨⟨0, hm⟩, ?_⟩
      ext a
      simp [Fin.ext_iff]
    · simp [h]
  rw [e]
  clear e
  induction k, hk using Nat.le_induction with
  | base => simp [sum_range_succ, Hub]; ring
  | succ k hk ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      ite_eq_right (by unfold Hub; omega), ite_eq_left (by unfold Hub; omega)]
    ring

/-! ## The number of ends -/

/-- The first hub. -/
def firstHub (hk : 6 ≤ k) (hm : 2 ≤ m) : Vtx k m :=
  ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), fun _ => rfl⟩

/-- The last hub. -/
def lastHub (hk : 6 ≤ k) (hm : 2 ≤ m) : Vtx k m :=
  ⟨(⟨2 * k - 1, by omega⟩, ⟨0, by omega⟩), fun _ => rfl⟩

lemma IsExtreme.eq (hk : 6 ≤ k) (hm : 2 ≤ m) {v : Vtx k m} (h : IsExtreme v) :
    v = firstHub hk hm ∨ v = lastHub hk hm := by
  refine h.imp (fun h => Vtx.ext' h ?_) (fun h => Vtx.ext' h ?_)
  · exact v.link_hub (by rw [h]; exact Or.inl rfl)
  · have h : v.level = 2 * k - 1 := h
    exact v.link_hub (by rw [h]; unfold Hub; omega)

/-- In every maximal collection of edge-disjoint paths of length `2 * k` in `chain k m`, one of the
two extreme hubs is an end of at least `(m - 1) / 4` paths. -/
theorem chain_endCount (hk : 6 ≤ k) (hm : 2 ≤ m)
    {C : Finset (Σ u v : Vtx k m, (chain k m).Walk u v)}
    (hC : IsMaximalPacking (chain k m) (2 * k) C) :
    ∃ x, m ≤ 4 * endCount C x + 1 := by
  classical
  have h1 := chain_card hk C (fun p => p.2.2.support)
    (fun p hp => pathList_support (hC.isPath p hp) (hC.length_eq p hp)) (maximal_iff.mp hC.maximal)
  have h2 : C.card ≤ endCount C (firstHub hk hm) + endCount C (lastHub hk hm) := by
    unfold endCount
    rw [← Set.ncard_coe_finset C]
    refine le_trans (Set.ncard_le_ncard (fun p hp => ?_) ?_) (Set.ncard_union_le _ _)
    · have hp : p ∈ C := hp
      have hl := pathList_support (hC.isPath p hp) (hC.length_eq p hp)
      have h0 : 0 < p.2.2.support.length := by rw [hl.len]; omega
      have e0 : p.2.2.support[0] = p.1 := by
        rw [← List.head_eq_getElem_zero p.2.2.support_ne_nil]; exact p.2.2.head_support
      have e1 : p.2.2.support[p.2.2.support.length - 1] = p.2.1 := by
        rw [← List.getLast_eq_getElem p.2.2.support_ne_nil]; exact p.2.2.getLast_support
      have := chain_ends hk hl h0
      rw [e0, e1] at this
      rcases this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (h.eq hk hm).imp (fun h => ⟨hp, Or.inl h⟩) (fun h => ⟨hp, Or.inl h⟩)
      · exact (h.eq hk hm).imp (fun h => ⟨hp, Or.inr h⟩) (fun h => ⟨hp, Or.inr h⟩)
    · exact (C.finite_toSet.subset fun p hp => hp.1).union (C.finite_toSet.subset fun p hp => hp.1)
  by_contra hcon
  push Not at hcon
  have a := hcon (firstHub hk hm)
  have b := hcon (lastHub hk hm)
  omega

end EvenPathPackings
