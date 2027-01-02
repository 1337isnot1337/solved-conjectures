import Conjectures.ErdosNesetrilStrongEdge.ExtensionCount
import Mathlib.Tactic.IntervalCases

/-!
# Extending a colouring after deleting centres: one and two degrees

`PROOF.md`, section "Removing centers while preserving the exact parity budget", the extension
theorem for `j = 1, 2`. Let `d` bound all degrees of `G`, let `U` be the centres and
`W = V \ U`; if `G[W]` (here `restrict G Uᶜ`) has a strong colouring with `B(d - j)` colours,
then `G` has a strong colouring with `B(d)` colours (the theorems do not record that the given
colouring of `G[W]` is kept; `extend_of_cross_keep` is the assembly step that keeps it):

* `extension_one_odd`: `j = 1`, `d` odd, `U` independent, every vertex of `W` has at most one
  centre neighbour;
* `extension_one_even`: `j = 1`, `d ≥ 2` even, `G[U]` of maximum degree at most one, every vertex
  of `W` has at most one centre neighbour;
* `extension_two_even`: `j = 2`, `d ≥ 2` even, `U` independent, every vertex of `W` has at most
  two centre neighbours;
* `extension_two_odd`: the same for odd `d ≥ 3`, assuming Brooks' theorem (`BrooksTheorem`).

The source cites Brooks' theorem, which is not in Mathlib; it is the explicit hypothesis
`BrooksTheorem`, in its standard clique form.
-/

open Finset

namespace ErdosNesetrilStrongEdge

open SimpleGraph GeneralPositionNordhausGaddum

noncomputable section

open Classical

set_option linter.unusedSectionVars false

/-- **Brooks' theorem** (assumed; Brooks 1941), clique form: a finite graph with maximum degree
at most `Δ ≥ 3` and no clique on `Δ + 1` vertices is `Δ`-colourable. -/
def BrooksTheorem : Prop :=
  ∀ (α : Type) [DecidableEq α] (J : SimpleGraph α) (S : Finset α) (Δ : ℕ), 3 ≤ Δ →
    (∀ x ∈ S, degIn J S x ≤ Δ) → (∀ Q ⊆ S, J.IsClique (Q : Set α) → Q.card ≤ Δ) →
      chiOn J S ≤ Δ

lemma B_succ_odd (t : ℕ) : B (2 * t + 1) - B (2 * t + 1 - 1) = 4 * t + 1 := by
  rw [show 2 * t + 1 - 1 = 2 * t by omega]
  unfold B
  rw [show (2 * t + 1) / 2 = t by omega, show 2 * t / 2 = t by omega]
  have : (2 * t + 1) ^ 2 = (2 * t) ^ 2 + 4 * t + 1 := by ring
  omega

lemma B_succ_even (t : ℕ) (ht : 1 ≤ t) : B (2 * t) - B (2 * t - 1) = 6 * t - 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega]
  unfold B
  rw [show (2 * (s + 1)) / 2 = s + 1 by omega, show (2 * s + 1) / 2 = s by omega]
  have : (2 * (s + 1)) ^ 2 + (s + 1) ^ 2 = (2 * s + 1) ^ 2 + s ^ 2 + (6 * s + 4) := by ring
  omega

lemma B_two_even (t : ℕ) (ht : 1 ≤ t) : B (2 * t) - B (2 * t - 2) = 10 * t - 5 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [show 2 * (s + 1) - 2 = 2 * s by omega]
  unfold B
  rw [show (2 * (s + 1)) / 2 = s + 1 by omega, show (2 * s) / 2 = s by omega]
  have : (2 * (s + 1)) ^ 2 + (s + 1) ^ 2 = (2 * s) ^ 2 + s ^ 2 + (10 * s + 5) := by ring
  omega

lemma B_two_odd (t : ℕ) (ht : 1 ≤ t) : B (2 * t + 1) - B (2 * t + 1 - 2) = 10 * t - 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [show 2 * (s + 1) + 1 - 2 = 2 * s + 1 by omega]
  unfold B
  rw [show (2 * (s + 1) + 1) / 2 = s + 1 by omega, show (2 * s + 1) / 2 = s by omega]
  have : (2 * (s + 1) + 1) ^ 2 + (s + 1) ^ 2 = (2 * s + 1) ^ 2 + s ^ 2 + (10 * s + 9) := by ring
  omega

lemma card_union4_le {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by
  have h1 := card_union_le (A ∪ B ∪ C) D
  have h2 := card_union_le (A ∪ B) C
  have h3 := card_union_le A B
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {U : Finset V}

lemma nbr_inter_eq_empty (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') {u : V} (hu : u ∈ U) :
    G.neighborFinset u ∩ U = ∅ := by
  ext x
  simp only [mem_inter, notMem_empty, iff_false, not_and]
  exact fun hx hxU => hU u hu x hxU (mem_nbr.mp hx)

lemma P4_eq_empty (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') {u : V} (hu : u ∈ U) :
    P4 G U u = ∅ := by
  unfold P4; rw [nbr_inter_eq_empty hU hu, biUnion_empty]

/-- With independent centres the fourth cover set is empty, so the closed neighbourhood of
`s(u, v)` in `X` is covered by the three counts of the two-step proof. -/
lemma card_closedIn_indep (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') {u v : V} (hu : u ∈ U)
    (hv : v ∉ U) (huv : G.Adj u v) :
    (closedIn G (crossEdges G U) u v).card ≤
      (P1 G U v).card + (P2 G U u v).card + (P3 G U v).card := by
  have hcov := closedIn_subset_cover hu hv huv
  rw [P4_eq_empty hU hu, union_empty] at hcov
  have h := card_le_card hcov
  have := card_union_le (P1 G U v ∪ P2 G U u v) (P3 G U v)
  have := card_union_le (P1 G U v) (P2 G U u v)
  omega

/-! ## One degree -/

/-- **Extension by one degree, odd `d`.** If `U` is independent and every vertex outside `U`
has at most one neighbour in `U`, if `G[V \ U]` has a strong colouring with `B(d - 1)`
colours, then `G` has a strong colouring with `B(d)` colours (that it can be chosen to keep the
given colouring of `G[V \ U]` is not part of this statement). -/
theorem extension_one_odd (hdeg : ∀ v, G.degree v ≤ d) (hd : Odd d)
    (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u')
    (h1 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card ≤ 1)
    (hW : HasStrongEdgeColoring (restrict G Uᶜ) (B (d - 1))) : HasStrongEdgeColoring G (B d) := by
  apply extend_of_cross 1 hW
  obtain ⟨t, rfl⟩ := hd
  rw [B_succ_odd]
  apply chiOn_le_of_deg_lt
  apply degIn_cross_lt
  · intro u hu v hv huv
    have hc := card_closedIn_indep hU hu hv huv
    have p1 := card_P1 hdeg U v
    have p2 := card_P2 hdeg h1 hu hv huv
    rw [Nat.sub_self, mul_zero] at p2
    have p3 := card_P3 hdeg h1 v
    have hs := h1 v hv
    set s := (G.neighborFinset v ∩ U).card
    interval_cases s <;> omega
  · intro u hu u' hu' h; exact absurd h (hU u hu u' hu')

/-- In the even one-step case, an edge inside `U` has its closed neighbourhood in the two stars. -/
lemma closedIn_subset_stars (hU : ∀ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 1)
    (h1 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card ≤ 1) {u u' : V} (hu : u ∈ U) (hu' : u' ∈ U)
    (huu : G.Adj u u') :
    closedIn G (crossEdges G U) u u' ⊆ star G u ∪ star G u' := by
  -- the key step, for one endpoint
  have key : ∀ {a b : V}, a ∈ U → b ∈ U → G.Adj a b → ∀ f ∈ crossEdges G U, ∀ y ∈ f,
      G.Adj a y → f ∈ star G a ∪ star G b := by
    intro a b ha hb hab f hf y hy hay
    obtain ⟨hfE, z, hz, hzU⟩ := mem_filter.mp hf
    have hfE' := mem_edgeFinset.mp hfE
    by_cases hyU : y ∈ U
    · have : y = b := card_le_one.mp (hU a ha) y (mem_inter.mpr ⟨mem_nbr.mpr hay, hyU⟩) b
        (mem_inter.mpr ⟨mem_nbr.mpr hab, hb⟩)
      subst this
      exact mem_union_right _ (mem_star.mpr ⟨hfE', hy⟩)
    · obtain ⟨rfl, hyz⟩ := eq_of_mem_out_in hfE' hy hyU hz hzU
      have : z = a := card_le_one.mp (h1 y hyU) z (mem_inter.mpr ⟨mem_nbr.mpr hyz, hzU⟩) a
        (mem_inter.mpr ⟨mem_nbr.mpr hay.symm, ha⟩)
      subst this
      exact mem_union_left _ (mem_star.mpr ⟨hfE', Sym2.mem_mk_right _ _⟩)
  intro f hf
  obtain ⟨hfX, y, hy, hadj⟩ := mem_filter.mp hf
  rcases hadj with h | h
  · exact key hu hu' huu f hfX y hy h
  · rw [union_comm]; exact key hu' hu huu.symm f hfX y hy h

/-- Two stars sharing the edge `s(a, b)` have at most `2d - 1` edges together. -/
lemma card_star_union_le (hdeg : ∀ v, G.degree v ≤ d) {a b : V} (hab : G.Adj a b) :
    (star G a ∪ star G b).card ≤ 2 * d - 1 := by
  have h := card_union_add_card_inter (star G a) (star G b)
  have hi : 1 ≤ (star G a ∩ star G b).card := card_pos.mpr ⟨s(a, b), mem_inter.mpr
    ⟨mem_star.mpr ⟨hab, Sym2.mem_mk_left _ _⟩, mem_star.mpr ⟨hab, Sym2.mem_mk_right _ _⟩⟩⟩
  rw [card_star, card_star] at h
  have := hdeg a; have := hdeg b
  omega

/-- **Extension by one degree, even `d ≥ 2`.** If `G[U]` has maximum degree at most one and every
vertex outside `U` has at most one neighbour in `U`, if `G[V \ U]` has a strong colouring with `B(d - 1)`
colours, then `G` has a strong colouring with `B(d)` colours (that it can be chosen to keep the
given colouring of `G[V \ U]` is not part of this statement). -/
theorem extension_one_even (hdeg : ∀ v, G.degree v ≤ d) (hd : Even d) (hd2 : 2 ≤ d)
    (hU : ∀ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 1)
    (h1 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card ≤ 1)
    (hW : HasStrongEdgeColoring (restrict G Uᶜ) (B (d - 1))) : HasStrongEdgeColoring G (B d) := by
  apply extend_of_cross 1 hW
  obtain ⟨t, rfl⟩ := hd
  rw [← two_mul] at hdeg hd2 ⊢
  rw [B_succ_even t (by omega)]
  apply chiOn_le_of_deg_lt
  apply degIn_cross_lt
  · intro u hu v hv huv
    have hcov := card_le_card (closedIn_subset_cover hu hv huv)
    have hu1 : u ∈ G.neighborFinset v ∩ U := mem_inter.mpr ⟨mem_nbr.mpr huv.symm, hu⟩
    have hs : (G.neighborFinset v ∩ U).card = 1 := le_antisymm (h1 v hv) (card_pos.mpr ⟨u, hu1⟩)
    have p1 := card_P1 hdeg U v
    have p2 := card_P2 hdeg h1 hu hv huv
    have p3 := card_P3 hdeg h1 v
    rw [hs] at p1 p3
    rw [show (1 : ℕ) - 1 = 0 from rfl, mul_zero] at p2
    -- `P1 ∪ P4` has at most `2d - 1` edges
    have h14 : (P1 G U v ∪ P4 G U u).card ≤ 2 * (2 * t) - 1 := by
      rcases (G.neighborFinset u ∩ U).eq_empty_or_nonempty with h0 | ⟨u', hu'⟩
      · have : P4 G U u = ∅ := by unfold P4; rw [h0, biUnion_empty]
        rw [this, union_empty]; omega
      · have hsingle : G.neighborFinset u ∩ U = {u'} :=
          eq_singleton_iff_unique_mem.mpr ⟨hu', fun w hw => card_le_one.mp (hU u hu) w hw u' hu'⟩
        have hsingle' : G.neighborFinset v ∩ U = {u} :=
          eq_singleton_iff_unique_mem.mpr ⟨hu1, fun w hw => card_le_one.mp (h1 v hv) w hw u hu1⟩
        have e1 : P1 G U v = star G u := by unfold P1; rw [hsingle', singleton_biUnion]
        have e4 : P4 G U u = star G u' := by unfold P4; rw [hsingle, singleton_biUnion]
        rw [e1, e4]
        exact card_star_union_le hdeg (mem_nbr.mp (mem_inter.mp hu').1)
    have := card_union_le (P1 G U v ∪ P4 G U u) (P2 G U u v ∪ P3 G U v)
    have := card_union_le (P2 G U u v) (P3 G U v)
    have hre : P1 G U v ∪ P2 G U u v ∪ P3 G U v ∪ P4 G U u =
        (P1 G U v ∪ P4 G U u) ∪ (P2 G U u v ∪ P3 G U v) := by
      ext; simp only [mem_union]; tauto
    rw [hre] at hcov
    omega
  · intro u hu u' hu' huu
    have := card_le_card (closedIn_subset_stars hU h1 hu hu' huu)
    have := card_star_union_le hdeg huu
    omega

/-! ## Two degrees -/

/-- **Extension by two degrees, even `d ≥ 2`.** If `U` is independent and every vertex outside
`U` has at most two neighbours in `U`, if `G[V \ U]` has a strong colouring with `B(d - 2)`
colours, then `G` has a strong colouring with `B(d)` colours (that it can be chosen to keep the
given colouring of `G[V \ U]` is not part of this statement). -/
theorem extension_two_even (hdeg : ∀ v, G.degree v ≤ d) (hd : Even d) (hd2 : 2 ≤ d)
    (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u')
    (h2 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card ≤ 2)
    (hW : HasStrongEdgeColoring (restrict G Uᶜ) (B (d - 2))) : HasStrongEdgeColoring G (B d) := by
  apply extend_of_cross 2 hW
  obtain ⟨t, rfl⟩ := hd
  rw [← two_mul] at hdeg hd2 ⊢
  rw [B_two_even t (by omega)]
  apply chiOn_le_of_deg_lt
  apply degIn_cross_lt
  · intro u hu v hv huv
    have hc := card_closedIn_indep hU hu hv huv
    have p1 := card_P1 hdeg U v
    have p2 := card_P2 hdeg h2 hu hv huv
    rw [show (2 : ℕ) - 1 = 1 from rfl, mul_one] at p2
    have p3 := card_P3 hdeg h2 v
    have hs := h2 v hv
    set s := (G.neighborFinset v ∩ U).card
    interval_cases s <;> omega
  · intro u hu u' hu' h; exact absurd h (hU u hu u' hu')

/-- Tightness in the odd two-step case: if a clique `Q ⊆ X` of size at least `5d - 5` contains
`s(u, v)` (`u ∈ U`, `v ∉ U`), then `v` has two centre neighbours, all of degree `d`, the edges at
them lie in `Q`, and steps 1 and 2 do not overlap. -/
lemma tight_two (hdeg : ∀ v, G.degree v ≤ d) (hd : 3 ≤ d) (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u')
    (h2 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card ≤ 2) {Q : Finset (Sym2 V)}
    (hQX : Q ⊆ crossEdges G U) (hcl : (conflictGraph G).IsClique (Q : Set (Sym2 V)))
    (hQ : 5 * d - 5 ≤ Q.card) {u v : V} (hu : u ∈ U) (hv : v ∉ U) (huv : G.Adj u v)
    (he : s(u, v) ∈ Q) :
    (G.neighborFinset v ∩ U).card = 2 ∧ P1 G U v ⊆ Q ∧ Disjoint (P1 G U v) (P2 G U u v) ∧
      (∀ z ∈ G.neighborFinset v ∩ U, G.degree z = d) ∧ Q.card ≤ 5 * d - 5 := by
  have hQcl := clique_subset_closedIn (crossEdges_subset U) hQX hcl huv he
  have hcov := hQcl.trans (closedIn_subset_cover hu hv huv)
  rw [P4_eq_empty hU hu, union_empty] at hcov
  have p1 := card_P1 hdeg U v
  have p2 := card_P2 hdeg h2 hu hv huv
  have p3 := card_P3 hdeg h2 v
  have hs2 := h2 v hv
  set s := (G.neighborFinset v ∩ U).card with hs
  have hY := card_le_card hcov
  have hY3 := card_union_le (P1 G U v ∪ P2 G U u v) (P3 G U v)
  have hY2 := card_union_le (P1 G U v) (P2 G U u v)
  simp only [show 2 - 1 = 1 by rfl, mul_one] at p2
  have hs_eq : s = 2 := by
    interval_cases s
    · omega
    · omega
    · rfl
  rw [hs_eq] at p1 p3
  have hsd : (2 : ℕ) * d + (d - 1) + (d - 2) * 2 = 5 * d - 5 := by omega
  refine ⟨hs_eq, ?_, ?_, ?_, by omega⟩
  · have hQY : Q = P1 G U v ∪ P2 G U u v ∪ P3 G U v := eq_of_subset_of_card_le hcov (by omega)
    exact hQY ▸ (subset_union_left.trans subset_union_left)
  · rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    have := card_union_add_card_inter (P1 G U v) (P2 G U u v)
    omega
  · intro z hz
    have hsplit : P1 G U v = star G z ∪ ((G.neighborFinset v ∩ U).erase z).biUnion (star G) := by
      unfold P1
      conv_lhs => rw [← insert_erase hz]
      rw [biUnion_insert]
    have hrest : (((G.neighborFinset v ∩ U).erase z).biUnion (star G)).card ≤
        ((G.neighborFinset v ∩ U).erase z).card * d :=
      card_biUnion_le_card_mul _ _ _ fun z' _ => by rw [card_star]; exact hdeg z'
    have hsum : (P1 G U v).card ≤ G.degree z + ((G.neighborFinset v ∩ U).erase z).card * d := by
      rw [hsplit]
      refine (card_union_le _ _).trans ?_
      rw [card_star]
      omega
    rw [card_erase_of_mem hz, ← hs, hs_eq] at hsum
    have := hdeg z
    omega

/-- In the odd two-step case the conflict graph on `X` has no clique on `5d - 5` edges. -/
lemma clique_le_two (hdeg : ∀ v, G.degree v ≤ d) (hd : 3 ≤ d)
    (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') (h2 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card ≤ 2)
    (Q : Finset (Sym2 V)) (hQX : Q ⊆ crossEdges G U)
    (hcl : (conflictGraph G).IsClique (Q : Set (Sym2 V))) : Q.card ≤ 5 * d - 6 := by
  by_contra hbig
  push Not at hbig
  have hQ : 5 * d - 5 ≤ Q.card := by omega
  obtain ⟨e0, he0⟩ : Q.Nonempty := card_pos.mp (by omega)
  obtain ⟨u, v0, rfl, huv0, hu⟩ := orient_cross (hQX he0)
  have hv0 : v0 ∉ U := fun h => hU u hu v0 h huv0
  obtain ⟨_, hP1, _, hdegs, hQle⟩ := tight_two hdeg hd hU h2 hQX hcl hQ hu hv0 huv0 he0
  have hu1 : u ∈ G.neighborFinset v0 ∩ U := mem_inter.mpr ⟨mem_nbr.mpr huv0.symm, hu⟩
  have hstar : ∀ z ∈ G.neighborFinset v0 ∩ U, star G z ⊆ Q := fun z hz =>
    (subset_biUnion_of_mem (star G) hz).trans hP1
  have hdu : G.degree u = d := hdegs u hu1
  -- facts at every neighbour `y` of `u`
  have hy : ∀ y ∈ G.neighborFinset u, y ∉ U ∧ s(u, y) ∈ Q := by
    intro y hy
    have hy' := mem_nbr.mp hy
    exact ⟨fun h => hU u hu y h hy', hstar u hu1 (mem_star.mpr ⟨hy', Sym2.mem_mk_left _ _⟩)⟩
  have ht : ∀ y ∈ G.neighborFinset u, (G.neighborFinset y ∩ U).card = 2 ∧ P1 G U y ⊆ Q ∧
      Disjoint (P1 G U y) (P2 G U u y) ∧ ∀ z ∈ G.neighborFinset y ∩ U, G.degree z = d :=
    fun y hy' => by
      obtain ⟨a, b, c, e, _⟩ := tight_two hdeg hd hU h2 hQX hcl hQ hu (hy y hy').1
        (mem_nbr.mp hy') (hy y hy').2
      exact ⟨a, b, c, e⟩
  -- the second centre at each neighbour of `u`
  have hex : ∀ y ∈ G.neighborFinset u, ∃ z ∈ G.neighborFinset y ∩ U, z ≠ u := fun y hy' =>
    exists_mem_ne (by rw [(ht y hy').1]; omega) u
  let zf : V → V := fun y => if h : ∃ z ∈ G.neighborFinset y ∩ U, z ≠ u then h.choose else u
  have hzf : ∀ y ∈ G.neighborFinset u, zf y ∈ G.neighborFinset y ∩ U ∧ zf y ≠ u := by
    intro y hy'
    simp only [zf, hex y hy', ↓reduceDIte]
    exact (hex y hy').choose_spec
  -- the second centres are distinct
  have hinj : ∀ y ∈ G.neighborFinset u, ∀ y' ∈ G.neighborFinset u, zf y = zf y' → y = y' := by
    intro y hy' y' hy'' hzz
    by_contra hne
    set z := zf y
    have hz := hzf y hy'
    have hz' := hzf y' hy''
    rw [← hzz] at hz'
    have hedge : G.Adj y' z := mem_nbr.mp (mem_inter.mp hz'.1).1
    have hin1 : s(y', z) ∈ P1 G U y := mem_biUnion.mpr ⟨z, hz.1,
      mem_star.mpr ⟨hedge, Sym2.mem_mk_right _ _⟩⟩
    have hin2 : s(y', z) ∈ P2 G U u y := mem_biUnion.mpr ⟨y',
      mem_erase.mpr ⟨Ne.symm hne, mem_sdiff.mpr ⟨hy'', (hy y' hy'').1⟩⟩,
      mem_image.mpr ⟨z, mem_erase.mpr ⟨hz.2, hz'.1⟩, rfl⟩⟩
    exact Finset.disjoint_left.mp (ht y hy').2.2.1 hin1 hin2
  set Z := insert u ((G.neighborFinset u).image zf)
  have hunot : u ∉ (G.neighborFinset u).image zf := by
    intro h
    obtain ⟨y, hy', hyu⟩ := mem_image.mp h
    exact (hzf y hy').2 hyu
  have hZcard : Z.card = d + 1 := by
    rw [card_insert_of_notMem hunot, card_image_of_injOn (fun y hy' y' hy'' h => hinj y hy' y' hy'' h),
      card_neighborFinset_eq_degree, hdu]
  have hZdeg : ∀ z ∈ Z, G.degree z = d := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hdu
    · obtain ⟨y, hy', rfl⟩ := mem_image.mp hz
      exact (ht y hy').2.2.2 _ (hzf y hy').1
  have hZstar : Z.biUnion (star G) ⊆ Q := by
    intro f hf
    obtain ⟨z, hz, hfz⟩ := mem_biUnion.mp hf
    rcases mem_insert.mp hz with rfl | hz
    · exact hstar z hu1 hfz
    · obtain ⟨y, hy', rfl⟩ := mem_image.mp hz
      exact (ht y hy').2.1 (mem_biUnion.mpr ⟨_, (hzf y hy').1, hfz⟩)
  have hZU : Z ⊆ U := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hu
    · obtain ⟨y, hy', rfl⟩ := mem_image.mp hz
      exact (mem_inter.mp (hzf y hy').1).2
  have hcard : (Z.biUnion (star G)).card = (d + 1) * d := by
    rw [Finset.card_biUnion]
    · rw [sum_congr rfl (fun z hz => by rw [card_star, hZdeg z hz]), sum_const, hZcard,
        smul_eq_mul]
    · intro z hz z' hz' hne
      show Disjoint (star G z) (star G z')
      rw [Finset.disjoint_left]
      intro f hf hf'
      obtain ⟨hfE, hzf⟩ := mem_star.mp hf
      obtain ⟨_, hzf'⟩ := mem_star.mp hf'
      exact hU z (hZU hz) z' (hZU hz') (adj_of_mem_edge hfE hzf hzf' hne)
  have := card_le_card hZstar
  rw [hcard] at this
  set p := (d + 1) * d with hp
  have h5 : p + 5 ≤ 5 * d := by omega
  nlinarith

/-- **Extension by two degrees, odd `d ≥ 3`**, assuming Brooks' theorem. If `U` is independent
and every vertex outside `U` has at most two neighbours in `U`, if `G[V \ U]` has a strong colouring with `B(d - 2)`
colours, then `G` has a strong colouring with `B(d)` colours (that it can be chosen to keep the
given colouring of `G[V \ U]` is not part of this statement). -/
theorem extension_two_odd (hBrooks : BrooksTheorem) (hdeg : ∀ v, G.degree v ≤ d) (hd : Odd d)
    (hd3 : 3 ≤ d) (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u')
    (h2 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card ≤ 2)
    (hW : HasStrongEdgeColoring (restrict G Uᶜ) (B (d - 2))) : HasStrongEdgeColoring G (B d) := by
  apply extend_of_cross 2 hW
  have hcol : B d - B (d - 2) = 5 * d - 6 := by
    obtain ⟨t, rfl⟩ := hd
    rw [B_two_odd t (by omega)]; omega
  rw [hcol]
  apply hBrooks _ _ _ _ (by omega)
  · have := degIn_cross_lt (m := 5 * d - 5) (U := U) (G := G)
      (fun u hu v hv huv => by
        have hc := card_closedIn_indep hU hu hv huv
        have p1 := card_P1 hdeg U v
        have p2 := card_P2 hdeg h2 hu hv huv
        rw [show (2 : ℕ) - 1 = 1 from rfl, mul_one] at p2
        have p3 := card_P3 hdeg h2 v
        have hs := h2 v hv
        set s := (G.neighborFinset v ∩ U).card
        interval_cases s <;> omega)
      (fun u hu u' hu' h => absurd h (hU u hu u' hu'))
    intro x hx; have := this x hx; omega
  · exact clique_le_two hdeg hd3 hU h2

end

end ErdosNesetrilStrongEdge
