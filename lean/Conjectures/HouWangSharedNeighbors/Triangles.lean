import Conjectures.HouWangSharedNeighbors.GraphBound
import Mathlib.Tactic.LinearCombination

/-!
# Fewest triangles in a regular graph

A `2l`-regular graph on `4l + 1` vertices has at least `l (l - 1)` triangles (Chung and Frankl,
1987, Theorems 5.1 and 5.2). The proof here splits the vertices along the neighbourhood of a vertex
in the fewest triangles. The case of equality is analysed in `Uniqueness.lean`.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The triangles of `H`, as three-element sets. -/
def tri (H : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun P => P.card = 3 ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y

/-- The edges of `H` inside `U`. -/
def prsIn (H : SimpleGraph V) (U : Finset V) : Finset (Finset V) := (prs H).filter (· ⊆ U)

/-- `H` with all edges not inside `U` removed. -/
def restr (H : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma prs_restr (H : SimpleGraph V) (U : Finset V) : prs (restr H U) = prsIn H U := by
  ext P
  simp only [prsIn, mem_filter, mem_prs]
  constructor
  · rintro ⟨x, y, ⟨h, hx, hy⟩, rfl⟩
    exact ⟨⟨x, y, h, rfl⟩, insert_subset hx (singleton_subset_iff.mpr hy)⟩
  · rintro ⟨⟨x, y, h, rfl⟩, hs⟩
    exact ⟨x, y, ⟨h, hs (by simp), hs (by simp)⟩, rfl⟩

lemma handshakeIn (H : SimpleGraph V) (U : Finset V) :
    ∑ v ∈ U, (nbIn H U v).card = 2 * (prsIn H U).card := by
  rw [← prs_restr, ← handshake, ← sum_subset (subset_univ U)]
  · refine sum_congr rfl fun v hv => ?_
    congr 1; ext w; simp [nbIn, restr, hv, and_comm]
  · intro v _ hv
    rw [card_eq_zero]; ext w; simp [restr, hv]

lemma mem_tri {H : SimpleGraph V} {P : Finset V} :
    P ∈ tri H ↔ P.card = 3 ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y := by simp [tri]

lemma insert_mem_tri {H : SimpleGraph V} {e : Finset V} {w : V} (he : e ∈ prs H)
    (hw : ∀ x ∈ e, H.Adj w x) : insert w e ∈ tri H := by
  have hwe : w ∉ e := fun h => (hw w h).ne rfl
  obtain ⟨a, b, hab, rfl⟩ := mem_prs.mp he
  rw [mem_tri, card_insert_of_notMem hwe, prs_card_two he]
  refine ⟨rfl, fun x hx y hy hxy => ?_⟩
  have ha := hw a (by simp)
  have hb := hw b (by simp)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | assumption | exact H.adj_symm (by assumption)

/-- Each triangle is counted three times through its vertices. -/
lemma sum_link_edges (H : SimpleGraph V) :
    ∑ v, (prsIn H (nb H v)).card = 3 * (tri H).card := by
  have h1 : ∀ v, (prsIn H (nb H v)).card = ((tri H).filter (v ∈ ·)).card := by
    intro v
    apply card_bij (fun e _ => insert v e)
    · intro e he
      obtain ⟨h1, h2⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨insert_mem_tri h1 fun x hx => mem_nb.mp (h2 hx), mem_insert_self _ _⟩
    · intro e he e' he' h
      have n1 : v ∉ e := fun h' => (mem_nb.mp ((mem_filter.mp he).2 h')).ne rfl
      have n2 : v ∉ e' := fun h' => (mem_nb.mp ((mem_filter.mp he').2 h')).ne rfl
      rw [← erase_insert n1, ← erase_insert n2, h]
    · intro P hP
      obtain ⟨hP, hv⟩ := mem_filter.mp hP
      obtain ⟨hc, had⟩ := mem_tri.mp hP
      refine ⟨P.erase v, mem_filter.mpr ⟨?_, fun x hx => ?_⟩, insert_erase hv⟩
      · obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (show (P.erase v).card = 2 by
          rw [card_erase_of_mem hv, hc])
        have ha : a ∈ P.erase v := by rw [he]; simp
        have hb : b ∈ P.erase v := by rw [he]; simp
        exact mem_prs.mpr ⟨a, b, had a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab, he⟩
      · exact mem_nb.mpr (had v hv x (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm)
  simp_rw [h1]
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V)) (t := tri H)
    (fun v P => v ∈ P)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this, sum_congr rfl (fun P hP => ?_), sum_const, smul_eq_mul, mul_comm]
  rw [filter_mem_eq_inter, univ_inter]; exact (mem_tri.mp hP).1

/-- The common neighbours in `W` of the points of `e`. -/
def cod (H : SimpleGraph V) (W e : Finset V) : Finset V := W.filter fun w => ∀ x ∈ e, H.Adj w x

/-- Triangles with an edge inside `U` and the third vertex in `W`. -/
def cone (H : SimpleGraph V) (U W : Finset V) : Finset (Finset V) :=
  (prsIn H U).biUnion fun e => (cod H W e).image fun w => insert w e

lemma cone_inter {H : SimpleGraph V} {U W : Finset V} (hd : Disjoint U W) {P : Finset V}
    (hP : P ∈ cone H U W) : P ∈ tri H ∧ (P ∩ U).card = 2 ∧ (P ∩ W).card = 1 := by
  simp only [cone, mem_biUnion, mem_image, prsIn, cod, mem_filter] at hP
  obtain ⟨e, ⟨he, heU⟩, w, ⟨hw, hwe⟩, rfl⟩ := hP
  have hwU : w ∉ U := fun h => disjoint_left.mp hd h hw
  refine ⟨insert_mem_tri he hwe, ?_, ?_⟩
  · rw [insert_inter_of_notMem hwU, inter_eq_left.mpr heU, prs_card_two he]
  · rw [insert_inter_of_mem hw, (disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left heU hd))]
    simp

lemma cone_card {H : SimpleGraph V} {U W : Finset V} (hd : Disjoint U W) :
    (cone H U W).card = ∑ e ∈ prsIn H U, (cod H W e).card := by
  have key : ∀ e ∈ prsIn H U, ∀ w ∈ cod H W e, insert w e ∩ U = e := by
    intro e he w hw
    rw [insert_inter_of_notMem (fun h => disjoint_left.mp hd h (mem_filter.mp hw).1),
      inter_eq_left.mpr (mem_filter.mp he).2]
  rw [cone, card_biUnion]
  · refine sum_congr rfl fun e he => card_image_of_injOn fun a ha b hb hab => ?_
    have h1 : a ∉ e := fun h => ((mem_filter.mp ha).2 a h).ne rfl
    have h2 : a ∈ insert b e := by rw [← show insert a e = insert b e from hab]; simp
    exact (mem_insert.mp h2).resolve_right h1
  · intro e he e' he' hne
    rw [Function.onFun, disjoint_left]
    intro P hP hP'
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hP
    obtain ⟨w', hw', h⟩ := mem_image.mp hP'
    exact hne (by rw [← key e he w hw, ← key e' he' w' hw', h])

/-- The edges inside `U` meeting a given edge. -/
lemma exists_touching {H : SimpleGraph V} {U : Finset V} {x y : V} (h : H.Adj x y) (hx : x ∈ U)
    (hy : y ∈ U) : ∃ Z ⊆ prsIn H U, (nbIn H U x).card + (nbIn H U y).card = Z.card + 1 ∧
      ∀ e ∈ Z, x ∈ e ∨ y ∈ e := by
  have hsub : (nbIn H U x).image (fun w => ({x, w} : Finset V)) ∪
      ((nbIn H U y).erase x).image (fun w => ({y, w} : Finset V)) ⊆ prsIn H U := by
    intro P hP
    rcases mem_union.mp hP with hP | hP <;> obtain ⟨w, hw, rfl⟩ := mem_image.mp hP
    · obtain ⟨a, b⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨pair_mem_prs.mpr b, insert_subset hx (singleton_subset_iff.mpr a)⟩
    · obtain ⟨a, b⟩ := mem_filter.mp (mem_of_mem_erase hw)
      exact mem_filter.mpr ⟨pair_mem_prs.mpr b, insert_subset hy (singleton_subset_iff.mpr a)⟩
  have inj : ∀ a b c : V, a ≠ b → ({a, b} : Finset V) = {a, c} → b = c := by
    intro a b c hab he
    have : b ∈ ({a, c} : Finset V) := he ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left (Ne.symm hab)
  refine ⟨_, hsub, ?_, fun e he => ?_⟩
  swap
  · rcases mem_union.mp he with he | he <;> obtain ⟨w, hw, rfl⟩ := mem_image.mp he <;> simp
  have hx' : x ∈ nbIn H U y := mem_filter.mpr ⟨hx, h.symm⟩
  have := card_pos.mpr ⟨x, hx'⟩
  rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, card_erase_of_mem hx']
  · omega
  · intro a ha b _ hab
    exact inj y a b (mem_filter.mp (mem_of_mem_erase ha)).2.ne hab
  · intro a ha b _ hab
    exact inj x a b (mem_filter.mp ha).2.ne hab
  · rw [disjoint_left]
    intro P hP hP'
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hP
    obtain ⟨w', hw', he⟩ := mem_image.mp hP'
    have : x ∈ ({y, w'} : Finset V) := he ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact h.ne h'
    · exact (ne_of_mem_erase hw') h'.symm

lemma nbIn_add_le {H : SimpleGraph V} {U : Finset V} {x y : V} (h : H.Adj x y) (hx : x ∈ U)
    (hy : y ∈ U) : (nbIn H U x).card + (nbIn H U y).card ≤ (prsIn H U).card + 1 := by
  obtain ⟨Z, hZ, h1, -⟩ := exists_touching h hx hy
  have := card_le_card hZ; omega

variable {H : SimpleGraph V} {S : Finset V} {l : ℕ}

/-- `H` is `2l`-regular on `S`, `|S| = 4l + 1`, and has no other edges. -/
structure Reg (H : SimpleGraph V) (S : Finset V) (l : ℕ) : Prop where
  card : S.card = 4 * l + 1
  deg : ∀ v ∈ S, (nb H v).card = 2 * l
  sup : ∀ x y, H.Adj x y → x ∈ S

/-- The vertices of `S` not adjacent or equal to `v`. -/
def far (H : SimpleGraph V) (S : Finset V) (v : V) : Finset V := (S \ nb H v).erase v

namespace Reg

variable (R : Reg H S l) {v : V} (hv : v ∈ S)
include R

lemma nb_sub : nb H v ⊆ S := fun w hw => R.sup w v (mem_nb.mp hw).symm

include hv

lemma v_mem : v ∈ S \ nb H v := mem_sdiff.mpr ⟨hv, fun h => (mem_nb.mp h).ne rfl⟩

lemma out_card : (S \ nb H v).card = 2 * l + 1 := by
  rw [card_sdiff_of_subset R.nb_sub, R.card, R.deg v hv]; omega

lemma far_card : (far H S v).card = 2 * l := by
  rw [far, card_erase_of_mem (R.v_mem hv), R.out_card hv]; omega

omit hv R in
lemma mem_far {y : V} : y ∈ far H S v ↔ y ≠ v ∧ y ∈ S ∧ ¬ H.Adj v y := by
  simp [far]

omit hv in
/-- The neighbours of a point of `far` lie in `nb v` and in `far`. -/
lemma far_deg {y : V} (hy : y ∈ far H S v) :
    (nbIn H (far H S v) y).card + (nbIn H (nb H v) y).card = 2 * l := by
  obtain ⟨h1, h2, h3⟩ := mem_far.mp hy
  rw [← R.deg y h2, ← card_union_of_disjoint]
  · congr 1; ext w
    simp only [nbIn, mem_union, mem_filter, mem_nb, mem_far]
    constructor
    · tauto
    · intro h
      by_cases hw : H.Adj v w
      · exact Or.inr ⟨hw, h⟩
      · exact Or.inl ⟨⟨fun e => h3 (e ▸ h.symm), R.sup w y h.symm, hw⟩, h⟩
  · rw [disjoint_left]; intro w hw hw'
    exact (mem_far.mp (mem_filter.mp hw).1).2.2 (mem_nb.mp (mem_filter.mp hw').1)

omit hv in
lemma near_deg {x : V} (hx : x ∈ nb H v) :
    (nbIn H (nb H v) x).card + (nbIn H (S \ nb H v) x).card = 2 * l := by
  rw [← R.deg x (R.nb_sub hx), ← card_union_of_disjoint]
  · congr 1; ext w
    simp only [nbIn, mem_union, mem_filter, mem_nb, mem_sdiff]
    constructor
    · tauto
    · intro h
      by_cases hw : H.Adj v w
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨⟨R.sup w x h.symm, hw⟩, h⟩
  · rw [disjoint_left]; intro w hw hw'
    exact (mem_sdiff.mp (mem_filter.mp hw').1).2 (mem_filter.mp hw).1

lemma near_deg' {x : V} (hx : x ∈ nb H v) :
    (nbIn H (nb H v) x).card + (nbIn H (far H S v) x).card + 1 = 2 * l := by
  rw [← R.near_deg hx]
  have : nbIn H (far H S v) x = (nbIn H (S \ nb H v) x).erase v := by
    ext w; simp only [nbIn, far, mem_filter, mem_erase]; tauto
  have hm : v ∈ nbIn H (S \ nb H v) x :=
    mem_filter.mpr ⟨R.v_mem hv, (mem_nb.mp hx).symm⟩
  rw [this, card_erase_of_mem hm]
  have : 0 < (nbIn H (S \ nb H v) x).card := card_pos.mpr ⟨v, hm⟩
  omega

/-- The set `far` spans `l` more edges than the neighbourhood. -/
lemma far_edges : (prsIn H (far H S v)).card = (prsIn H (nb H v)).card + l := by
  have h1 := sum_congr rfl (fun y (hy : y ∈ far H S v) => R.far_deg hy)
  have h2 := sum_congr rfl (fun x (hx : x ∈ nb H v) => R.near_deg' hv hx)
  rw [sum_add_distrib, sum_const, smul_eq_mul, R.far_card hv, handshakeIn] at h1
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, R.deg v hv,
    handshakeIn] at h2
  have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := far H S v) (t := nb H v) H.Adj
  simp only [bipartiteAbove, bipartiteBelow] at h3
  have h4 : ∑ x ∈ nb H v, (nbIn H (far H S v) x).card =
      ∑ b ∈ nb H v, ((far H S v).filter (fun a => H.Adj a b)).card :=
    sum_congr rfl fun b _ => by simp only [nbIn, SimpleGraph.adj_comm]
  simp only [nbIn] at *
  linarith

omit hv in
lemma cod_far {e : Finset V} (he : e ∈ prsIn H (far H S v)) (hv : v ∈ S) :
    2 * l ≤ (cod H (nb H v) e).card + (prsIn H (far H S v)).card + 1 := by
  obtain ⟨he, hs⟩ := mem_filter.mp he
  obtain ⟨x, y, hxy, rfl⟩ := mem_prs.mp he
  have hx := hs (show x ∈ ({x, y} : Finset V) by simp)
  have hy := hs (show y ∈ ({x, y} : Finset V) by simp)
  have h1 := nbIn_add_le hxy hx hy
  have h2 := R.far_deg hx
  have h3 := R.far_deg hy
  have h4 := card_union_add_card_inter (nbIn H (nb H v) x) (nbIn H (nb H v) y)
  have h5 : (nbIn H (nb H v) x ∪ nbIn H (nb H v) y).card ≤ 2 * l := by
    rw [← R.deg v hv]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h6 : nbIn H (nb H v) x ∩ nbIn H (nb H v) y = cod H (nb H v) {x, y} := by
    ext w; simp only [nbIn, cod, mem_inter, mem_filter, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq, H.adj_comm w]; tauto
  rw [h6] at h4; omega

omit hv in
lemma cod_near {e : Finset V} (he : e ∈ prsIn H (nb H v)) (hv : v ∈ S) :
    2 * l ≤ (cod H (S \ nb H v) e).card + (prsIn H (nb H v)).card + 2 := by
  obtain ⟨he, hs⟩ := mem_filter.mp he
  obtain ⟨x, y, hxy, rfl⟩ := mem_prs.mp he
  have hx := hs (show x ∈ ({x, y} : Finset V) by simp)
  have hy := hs (show y ∈ ({x, y} : Finset V) by simp)
  have h1 := nbIn_add_le hxy hx hy
  have h2 := R.near_deg hx
  have h3 := R.near_deg hy
  have h4 := card_union_add_card_inter (nbIn H (S \ nb H v) x) (nbIn H (S \ nb H v) y)
  have h5 : (nbIn H (S \ nb H v) x ∪ nbIn H (S \ nb H v) y).card ≤ 2 * l + 1 := by
    rw [← R.out_card hv]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h6 : nbIn H (S \ nb H v) x ∩ nbIn H (S \ nb H v) y = cod H (S \ nb H v) {x, y} := by
    ext w; simp only [nbIn, cod, mem_inter, mem_filter, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq, H.adj_comm w]; tauto
  rw [h6] at h4; omega

omit hv in
/-- The triangles split into cones over the edges inside the two parts. -/
lemma tri_ge : ∑ e ∈ prsIn H (nb H v), (cod H (S \ nb H v) e).card +
    ∑ e ∈ prsIn H (far H S v), (cod H (nb H v) e).card +
      ((tri H).filter (· ⊆ far H S v)).card ≤ (tri H).card := by
  have d1 : Disjoint (nb H v) (S \ nb H v) := disjoint_sdiff
  have d2 : Disjoint (far H S v) (nb H v) := by
    rw [disjoint_left]; intro w hw hw'; exact (mem_far.mp hw).2.2 (mem_nb.mp hw')
  rw [← cone_card d1, ← cone_card d2, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · refine card_le_card (union_subset (union_subset ?_ ?_) (filter_subset _ _))
    exacts [fun P hP => (cone_inter d1 hP).1, fun P hP => (cone_inter d2 hP).1]
  · rw [disjoint_left]; intro P hP hP'
    have h0 : P ∩ nb H v = ∅ := disjoint_iff_inter_eq_empty.mp
      (disjoint_of_subset_left (mem_filter.mp hP').2 d2)
    rcases mem_union.mp hP with h | h
    · have := (cone_inter d1 h).2.1; rw [h0] at this; simp at this
    · have := (cone_inter d2 h).2.2; rw [h0] at this; simp at this
  · rw [disjoint_left]; intro P hP hP'
    have := (cone_inter d1 hP).2.1
    have := (cone_inter d2 hP').2.2
    omega

omit hv in
/-- If there are at most `l (l - 1)` triangles, some vertex lies in none and there are exactly
`l (l - 1)`. -/
theorem few_tri (hl : 1 ≤ l) (hT : (tri H).card ≤ l * (l - 1)) :
    ∃ v ∈ S, prsIn H (nb H v) = ∅ ∧ (tri H).card = l * (l - 1) := by
  have hne : S.Nonempty := card_pos.mp (by rw [R.card]; omega)
  obtain ⟨v, hv, hmin⟩ := exists_min_image S (fun v => (prsIn H (nb H v)).card) hne
  set t := (prsIn H (nb H v)).card with ht
  have h1 : (4 * l + 1) * t ≤ 3 * (tri H).card := by
    rw [← sum_link_edges, ← R.card, ← smul_eq_mul]
    exact (card_nsmul_le_sum S _ _ hmin).trans (sum_le_sum_of_subset (subset_univ S))
  have h2 := R.tri_ge (v := v)
  have h3 := card_nsmul_le_sum (prsIn H (nb H v)) (fun e => (cod H (S \ nb H v) e).card)
    (2 * l - 2 - t) (fun e he => by have := R.cod_near he hv; omega)
  have h4 := card_nsmul_le_sum (prsIn H (far H S v)) (fun e => (cod H (nb H v) e).card)
    (l - 1 - t) (fun e he => by
      have := R.cod_far he hv; rw [R.far_edges hv] at this; omega)
  rw [R.far_edges hv, smul_eq_mul, ← ht] at h4
  rw [smul_eq_mul, ← ht] at h3
  obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have ht0 : t = 0 := by
    by_contra h0
    have h5 : t + 1 ≤ p := by
      by_contra h; push Not at h
      have : p ≤ t := by omega
      nlinarith [Nat.mul_le_mul_left (3 * (p + 1)) this, Nat.pos_of_ne_zero h0]
    obtain ⟨s, rfl⟩ : ∃ s, p = t + 1 + s := ⟨p - (t + 1), by omega⟩
    rw [show 2 * (t + 1 + s + 1) - 2 - t = t + 2 + 2 * s by omega] at h3
    rw [show t + 1 + s - t = 1 + s by omega] at h4
    nlinarith [Nat.pos_of_ne_zero h0]
  refine ⟨v, hv, card_eq_zero.mp ht0, ?_⟩
  rw [ht0] at h4
  simp only [Nat.sub_zero] at h4
  nlinarith

end Reg

end

end HouWangSharedNeighbors
