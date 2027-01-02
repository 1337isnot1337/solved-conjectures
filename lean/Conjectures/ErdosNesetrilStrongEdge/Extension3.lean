import Conjectures.ErdosNesetrilStrongEdge.Extension

/-!
# A third degree for even starting degree, and the clique estimate

`PROOF.md`, section "A third degree when the starting degree bound is even".

* `cliqueEstimate`: with independent centres, every exterior vertex seeing at most `a` centres
  and maximum degree at most `d`, every nonempty clique `Q` of `H[X]` satisfies
  `|Q| ≤ s·d - (s - r) + r(d - s) + min(r, a - r)(d - 1)`, where `x` is an exterior vertex
  maximising the number `r` of centres joined to `x` by a member of `Q`, and `s = |N(x) ∩ U|`.
* `clique_le_three`: for `a = 3` and `d ≥ 4`, `ω(H[X]) ≤ 6d - 8`.
* `extension_three`: for even `d ≥ 4`, independent `U` and at most three centre neighbours per
  exterior vertex, if `G[V \ U]` has a strong `B(d - 3)`-colouring then `G` has a strong `B(d)`-colouring. This
  uses Brooks' theorem and the theorem of Cranston and Rabern, *Graphs with χ = Δ have big
  cliques* (explicit hypotheses `BrooksTheorem`, `CranstonRabernTheorem`).
* `degree_restrict_le_sub_two`: the sufficient condition for the two-step degree drop.
* `double_coverage_count`: in a `d`-regular host with independent centres and exact double
  coverage, `(d + 2)|U| = 2|V|`.
-/

open Finset

namespace ErdosNesetrilStrongEdge

open SimpleGraph GeneralPositionNordhausGaddum

noncomputable section

open Classical

set_option linter.unusedSectionVars false

/-- **Theorem of Cranston and Rabern** (assumed; *Graphs with χ = Δ have big cliques*, SIAM J.
Discrete Math. 2015, arXiv:1305.3526): a finite graph of maximum degree `Δ ≥ 13` with no clique
on `Δ - 3` vertices has chromatic number at most `Δ - 1`. -/
def CranstonRabernTheorem : Prop :=
  ∀ (α : Type) [DecidableEq α] (J : SimpleGraph α) (S : Finset α) (Δ : ℕ), 13 ≤ Δ →
    (∀ x ∈ S, degIn J S x ≤ Δ) → (∃ x ∈ S, degIn J S x = Δ) →
    (∀ Q ⊆ S, J.IsClique (Q : Set α) → Q.card + 4 ≤ Δ) → chiOn J S ≤ Δ - 1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {U : Finset V}

/-- The centres joined to `y` by a member of `Q`. -/
def load (U : Finset V) (Q : Finset (Sym2 V)) (y : V) : Finset V :=
  U.filter (fun z => s(z, y) ∈ Q)

lemma B_three_even (t : ℕ) (ht : 2 ≤ t) : B (2 * t) - B (2 * t - 3) = 16 * t - 13 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  rw [show 2 * (s + 2) - 3 = 2 * s + 1 by omega]
  unfold B
  rw [show (2 * (s + 2)) / 2 = s + 2 by omega, show (2 * s + 1) / 2 = s by omega]
  have : (2 * (s + 2)) ^ 2 + (s + 2) ^ 2 = (2 * s + 1) ^ 2 + s ^ 2 + (16 * s + 19) := by ring
  omega

/-- **The clique estimate for the removed edges.** -/
theorem cliqueEstimate (hdeg : ∀ v, G.degree v ≤ d) (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u')
    {a : ℕ} (ha : ∀ y ∉ U, (G.neighborFinset y ∩ U).card ≤ a) {Q : Finset (Sym2 V)}
    (hQX : Q ⊆ crossEdges G U) (hcl : (conflictGraph G).IsClique (Q : Set (Sym2 V)))
    (hQ : Q.Nonempty) :
    ∃ x ∉ U, (∀ y ∉ U, (load U Q y).card ≤ (load U Q x).card) ∧
      load U Q x ⊆ G.neighborFinset x ∩ U ∧ 0 < (load U Q x).card ∧
      Q.card + ((G.neighborFinset x ∩ U).card - (load U Q x).card) ≤
        (G.neighborFinset x ∩ U).card * d +
          (load U Q x).card * (d - (G.neighborFinset x ∩ U).card) +
          min (load U Q x).card (a - (load U Q x).card) * (d - 1) := by
  -- every member of `Q` is `s(z, y)` with `z ∈ U`, `y ∉ U`, `z ∈ load y`
  have horient : ∀ f ∈ Q, ∃ z y, f = s(z, y) ∧ G.Adj z y ∧ z ∈ U ∧ y ∉ U := by
    intro f hf
    obtain ⟨z, y, rfl, hzy, hz⟩ := orient_cross (hQX hf)
    exact ⟨z, y, rfl, hzy, hz, fun h => hU z hz y h hzy⟩
  have hload_sub : ∀ y, load U Q y ⊆ G.neighborFinset y ∩ U := by
    intro y z hz
    obtain ⟨hzU, hzQ⟩ := mem_filter.mp hz
    have := mem_edgeFinset.mp (crossEdges_subset U (hQX hzQ))
    exact mem_inter.mpr ⟨mem_nbr.mpr (show G.Adj z y from this).symm, hzU⟩
  obtain ⟨f0, hf0⟩ := hQ
  obtain ⟨z0, y0, rfl, _, hz0, hy0⟩ := horient _ hf0
  obtain ⟨x, hx, hmax⟩ := exists_max_image Uᶜ (fun y => (load U Q y).card)
    ⟨y0, mem_compl.mpr hy0⟩
  have hxU : x ∉ U := mem_compl.mp hx
  have hmax' : ∀ y ∉ U, (load U Q y).card ≤ (load U Q x).card :=
    fun y hy => hmax y (mem_compl.mpr hy)
  have hrpos : 0 < (load U Q x).card := by
    have : z0 ∈ load U Q y0 := mem_filter.mpr ⟨hz0, hf0⟩
    exact lt_of_lt_of_le (card_pos.mpr ⟨z0, this⟩) (hmax' y0 hy0)
  obtain ⟨u0, hu0⟩ := card_pos.mp hrpos
  obtain ⟨hu0U, hu0Q⟩ := mem_filter.mp hu0
  have hu0x : G.Adj u0 x := mem_edgeFinset.mp (crossEdges_subset U (hQX hu0Q))
  set C := G.neighborFinset x ∩ U with hC
  set L := load U Q x with hL
  have hCc : C.card = (G.neighborFinset x ∩ U).card := rfl
  have hLc : L.card = (load U Q x).card := rfl
  have hLC : L ⊆ C := hload_sub x
  set A1 := C.biUnion (star G) \ (C \ L).image (fun z => s(z, x))
  set A2 := (G.neighborFinset x \ U).biUnion (fun y => (load U Q y).image (fun z => s(z, y)))
  set A3 := (((G.neighborFinset u0).erase x).filter (fun y => L ⊆ G.neighborFinset y ∩ U)).biUnion
    (fun y => (load U Q y \ C).image (fun z => s(z, y)))
  -- covering
  have hcov : Q ⊆ A1 ∪ A2 ∪ A3 := by
    intro f hf
    obtain ⟨z, y, rfl, hzy, hzU, hyU⟩ := horient f hf
    have hzl : z ∈ load U Q y := mem_filter.mpr ⟨hzU, hf⟩
    simp only [mem_union]
    by_cases hzC : z ∈ C
    · left; left
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z, hzC, mem_star.mpr ⟨hzy, Sym2.mem_mk_left _ _⟩⟩, ?_⟩
      intro h
      obtain ⟨z', hz', he⟩ := mem_image.mp h
      obtain ⟨hz'C, hz'L⟩ := mem_sdiff.mp hz'
      apply hz'L
      refine mem_filter.mpr ⟨(mem_inter.mp hz'C).2, ?_⟩
      rw [he]; exact hf
    by_cases hxy : G.Adj x y
    · left; right
      exact mem_biUnion.mpr ⟨y, mem_sdiff.mpr ⟨mem_nbr.mpr hxy, hyU⟩, mem_image.mpr ⟨z, hzl, rfl⟩⟩
    · right
      have hyx : y ≠ x := by
        rintro rfl
        exact hzC (mem_inter.mpr ⟨mem_nbr.mpr hzy.symm, hzU⟩)
      -- every centre of `L` is adjacent to `y`
      have hLy : ∀ w ∈ L, G.Adj w y := by
        intro w hw
        obtain ⟨hwU, hwQ⟩ := mem_filter.mp hw
        have hwC : w ∈ C := hLC hw
        have hne : s(w, x) ≠ s(z, y) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hzC (h1 ▸ hwC)
          · exact hxU (by rw [h2]; exact hzU)
        obtain ⟨_, _, _, p, hp, q, hq, hpq⟩ := hcl hwQ hf hne
        rcases Sym2.mem_iff.mp hp with rfl | rfl <;> rcases Sym2.mem_iff.mp hq with rfl | rfl
        · rcases hpq with rfl | h
          · exact absurd hwC hzC
          · exact absurd h (hU p hwU q hzU)
        · rcases hpq with rfl | h
          · exact absurd hwU hyU
          · exact h
        · rcases hpq with rfl | h
          · exact absurd hzU hxU
          · exact absurd (mem_inter.mpr ⟨mem_nbr.mpr h, hzU⟩) hzC
        · rcases hpq with rfl | h
          · exact absurd rfl hyx
          · exact absurd h hxy
      refine mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, mem_nbr.mpr (hLy u0 hu0)⟩,
        fun w hw => mem_inter.mpr ⟨mem_nbr.mpr (hLy w hw).symm, (mem_filter.mp hw).1⟩⟩, ?_⟩
      exact mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hzl, hzC⟩, rfl⟩
  -- the three counts
  have hA1 : A1.card + (C.card - L.card) ≤ C.card * d := by
    have himg : (C \ L).image (fun z => s(z, x)) ⊆ C.biUnion (star G) := by
      intro f hf
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hf
      have hzC := (mem_sdiff.mp hz).1
      exact mem_biUnion.mpr ⟨z, hzC, mem_star.mpr ⟨(mem_nbr.mp (mem_inter.mp hzC).1).symm,
        Sym2.mem_mk_left _ _⟩⟩
    have hcimg : ((C \ L).image (fun z => s(z, x))).card = C.card - L.card := by
      rw [card_image_of_injective _ (fun z z' h => Sym2.congr_left.mp h), card_sdiff_of_subset hLC]
    have h1 : A1.card + ((C \ L).image (fun z => s(z, x))).card = (C.biUnion (star G)).card := by
      rw [card_sdiff_of_subset himg]
      exact Nat.sub_add_cancel (card_le_card himg)
    have h2 : (C.biUnion (star G)).card ≤ C.card * d :=
      card_biUnion_le_card_mul _ _ _ fun z _ => by rw [card_star]; exact hdeg z
    omega
  have hA2 : A2.card ≤ L.card * (d - C.card) := by
    have := card_biUnion_le_card_mul (G.neighborFinset x \ U)
      (fun y => (load U Q y).image (fun z => s(z, y))) L.card fun y hy =>
        card_image_le.trans (hmax' y (mem_sdiff.mp hy).2)
    have h3 := card_sdiff_add_card_inter (G.neighborFinset x) U
    have h4 := card_nbr_le hdeg x
    have h5 : (G.neighborFinset x \ U).card ≤ d - C.card := by omega
    have h6 : A2.card ≤ (G.neighborFinset x \ U).card * L.card := this
    rw [Nat.mul_comm L.card]
    exact h6.trans (Nat.mul_le_mul_right _ h5)
  have hA3 : A3.card ≤ min L.card (a - L.card) * (d - 1) := by
    have := card_biUnion_le_card_mul
      (((G.neighborFinset u0).erase x).filter (fun y => L ⊆ G.neighborFinset y ∩ U))
      (fun y => (load U Q y \ C).image (fun z => s(z, y))) (min L.card (a - L.card))
      fun y hy => by
        obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
        have hyU : y ∉ U := fun h => hU u0 hu0U y h (mem_nbr.mp (mem_erase.mp hy1).2)
        refine card_image_le.trans (le_min ?_ ?_)
        · exact (card_le_card sdiff_subset).trans (hmax' y hyU)
        · have hsub : load U Q y \ C ⊆ (G.neighborFinset y ∩ U) \ L := by
            intro z hz
            obtain ⟨hz1, hz2⟩ := mem_sdiff.mp hz
            exact mem_sdiff.mpr ⟨hload_sub y hz1, fun h => hz2 (hLC h)⟩
          refine (card_le_card hsub).trans ?_
          rw [card_sdiff_of_subset hy2]
          have := ha y hyU
          omega
    have hcard : (((G.neighborFinset u0).erase x).filter
        (fun y => L ⊆ G.neighborFinset y ∩ U)).card ≤ d - 1 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_erase_of_mem (mem_nbr.mpr hu0x)]
      have := card_nbr_le hdeg u0
      omega
    rw [Nat.mul_comm]
    exact this.trans (Nat.mul_le_mul_right _ hcard)
  refine ⟨x, hxU, hmax', hLC, hrpos, ?_⟩
  rw [← hCc, ← hLc]
  have := card_le_card hcov
  have := card_union_le (A1 ∪ A2) A3
  have := card_union_le A1 A2
  omega

/-- For `a = 3` and `d ≥ 4`, every clique of `H[X]` has at most `6d - 8` members. -/
theorem clique_le_three (hdeg : ∀ v, G.degree v ≤ d) (hd : 4 ≤ d)
    (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') (h3 : ∀ y ∉ U, (G.neighborFinset y ∩ U).card ≤ 3)
    (Q : Finset (Sym2 V)) (hQX : Q ⊆ crossEdges G U)
    (hcl : (conflictGraph G).IsClique (Q : Set (Sym2 V))) : Q.card ≤ 6 * d - 8 := by
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp
  obtain ⟨x, hx, -, hLC, hr, hest⟩ := cliqueEstimate hdeg hU h3 hQX hcl hQ
  have hs := h3 x hx
  have hrs := card_le_card hLC
  set s := (G.neighborFinset x ∩ U).card
  set r := (load U Q x).card
  interval_cases s <;> interval_cases r <;> norm_num [min_def] at hest <;> omega

/-- **Extension by three degrees for even `d ≥ 4`**, assuming Brooks' theorem and the theorem
of Cranston and Rabern. If `U` is independent and every vertex outside `U` has at most three
neighbours in `U`, if `G[V \ U]` has a strong colouring with `B(d - 3)`
colours, then `G` has a strong colouring with `B(d)` colours (that it can be chosen to keep the
given colouring of `G[V \ U]` is not part of this statement). -/
theorem extension_three (hBrooks : BrooksTheorem) (hCR : CranstonRabernTheorem)
    (hdeg : ∀ v, G.degree v ≤ d) (hd : Even d) (hd4 : 4 ≤ d)
    (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') (h3 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card ≤ 3)
    (hW : HasStrongEdgeColoring (restrict G Uᶜ) (B (d - 3))) : HasStrongEdgeColoring G (B d) := by
  apply extend_of_cross 3 hW
  have hcol : B d - B (d - 3) = 8 * d - 13 := by
    obtain ⟨t, rfl⟩ := hd
    rw [← two_mul, B_three_even t (by omega)]; omega
  rw [hcol]
  -- the open conflict degree on `X` is at most `8d - 12`
  have hdegX := degIn_cross_lt (m := 8 * d - 11) (U := U) (G := G)
    (fun u hu v hv huv => by
      have hc := card_closedIn_indep hU hu hv huv
      have p1 := card_P1 hdeg U v
      have p2 := card_P2 hdeg h3 hu hv huv
      rw [show (3 : ℕ) - 1 = 2 from rfl] at p2
      have p3 := card_P3 hdeg h3 v
      have hs := h3 v hv
      set s := (G.neighborFinset v ∩ U).card
      interval_cases s <;> omega)
    (fun u hu u' hu' h => absurd h (hU u hu u' hu'))
  have hcl := clique_le_three hdeg hd4 hU h3
  by_cases hmax : ∃ x ∈ crossEdges G U, degIn (conflictGraph G) (crossEdges G U) x = 8 * d - 12
  · have := hCR _ (conflictGraph G) (crossEdges G U) (8 * d - 12) (by omega)
      (fun x hx => by have := hdegX x hx; omega) hmax
      (fun Q hQ hQcl => by have := hcl Q hQ hQcl; omega)
    omega
  · push Not at hmax
    exact hBrooks _ _ _ _ (by omega)
      (fun x hx => by have := hdegX x hx; have := hmax x hx; omega)
      (fun Q hQ hQcl => by have := hcl Q hQ hQcl; omega)

/-- In `G[V \ U]` the degree of an exterior vertex drops by its number of centre neighbours. -/
lemma degree_restrict_compl {w : V} (hw : w ∉ U) :
    (restrict G Uᶜ).degree w + (G.neighborFinset w ∩ U).card = G.degree w := by
  rw [degree_eq_card_filter, ← card_neighborFinset_eq_degree]
  have : univ.filter ((restrict G Uᶜ).Adj w) = G.neighborFinset w \ U := by
    ext y
    rw [mem_filter, mem_sdiff, mem_nbr]
    change (y ∈ univ ∧ G.Adj w y ∧ w ∈ Uᶜ ∧ y ∈ Uᶜ) ↔ _
    simp only [mem_univ, true_and, mem_compl]
    tauto
  rw [this, card_sdiff_add_card_inter]

/-- **Sufficient condition for the two-step degree drop.** If every vertex outside `U` has at
most two centre neighbours, every vertex of degree `d` outside `U` has exactly two, and every
vertex of degree `d - 1` outside `U` has at least one, then `G[V \ U]` has maximum degree at most
`d - 2`. -/
theorem degree_restrict_le_sub_two (hdeg : ∀ v, G.degree v ≤ d)
    (hd : ∀ w ∉ U, G.degree w = d → (G.neighborFinset w ∩ U).card = 2)
    (hd1 : ∀ w ∉ U, G.degree w = d - 1 → 1 ≤ (G.neighborFinset w ∩ U).card) :
    ∀ w, (restrict G Uᶜ).degree w ≤ d - 2 := by
  intro w
  by_cases hw : w ∈ U
  · rw [degree_restrict_of_not_mem (by simpa using hw)]; exact Nat.zero_le _
  · have h := degree_restrict_compl (G := G) hw
    have := hdeg w
    by_cases h1 : G.degree w = d
    · have := hd w hw h1; omega
    by_cases h2 : G.degree w = d - 1
    · have := hd1 w hw h2; omega
    omega

/-- With independent centres, the removed edges are the disjoint union of the centre stars. -/
lemma card_crossEdges_centres (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') :
    (crossEdges G U).card = ∑ u ∈ U, G.degree u := by
  have heq : crossEdges G U = U.biUnion (star G) := by
    ext f
    simp only [crossEdges, mem_filter, mem_biUnion, mem_star, mem_edgeFinset]
    constructor
    · rintro ⟨hf, z, hz, hzU⟩; exact ⟨z, hzU, hf, hz⟩
    · rintro ⟨z, hzU, hf, hz⟩; exact ⟨hf, z, hz, hzU⟩
  rw [heq, Finset.card_biUnion]
  · exact sum_congr rfl fun u _ => card_star u
  · intro z hz z' hz' hne
    show Disjoint (star G z) (star G z')
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨hfE, hzf⟩ := mem_star.mp hf
    obtain ⟨_, hzf'⟩ := mem_star.mp hf'
    exact hU z hz z' hz' (adj_of_mem_edge hfE hzf hzf' hne)

/-- With independent centres, each removed edge has exactly one exterior endpoint. -/
lemma card_crossEdges_exterior (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') :
    (crossEdges G U).card = ∑ w ∈ Uᶜ, (G.neighborFinset w ∩ U).card := by
  have heq : crossEdges G U =
      Uᶜ.biUnion (fun w => (G.neighborFinset w ∩ U).image (fun u => s(u, w))) := by
    ext f
    rw [mem_biUnion]
    constructor
    · intro hf
      obtain ⟨u, w, rfl, huw, hu⟩ := orient_cross hf
      have hw : w ∉ U := fun h => hU u hu w h huw
      exact ⟨w, mem_compl.mpr hw, mem_image.mpr ⟨u, mem_inter.mpr ⟨mem_nbr.mpr huw.symm, hu⟩, rfl⟩⟩
    · rintro ⟨w, -, hf⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hf
      obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr (mem_nbr.mp hu1).symm, u, Sym2.mem_mk_left _ _, hu2⟩
  rw [heq, Finset.card_biUnion]
  · exact sum_congr rfl fun w _ =>
      card_image_of_injective _ (fun u u' h => Sym2.congr_right.mp (by rwa [Sym2.eq_swap,
        Sym2.eq_swap (a := u')] at h))
  · intro w hw w' hw' hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hf
    obtain ⟨u', hu', he⟩ := mem_image.mp hf'
    rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne h2.symm
    · exact mem_compl.mp hw (h1 ▸ (mem_inter.mp hu').2)

/-- **Counting remark.** In a `d`-regular host with independent centres and exact double coverage
of the exterior, `(d + 2)|U| = 2|V|`. -/
theorem double_coverage_count (hreg : ∀ v, G.degree v = d) (hU : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u')
    (h2 : ∀ w ∉ U, (G.neighborFinset w ∩ U).card = 2) :
    (d + 2) * U.card = 2 * Fintype.card V := by
  have h1 := card_crossEdges_centres hU
  rw [card_crossEdges_exterior hU, sum_congr rfl (fun w hw => h2 w (mem_compl.mp hw)),
    sum_congr rfl (fun u _ => hreg u), sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    card_compl] at h1
  have := card_le_univ U
  have : (Fintype.card V - U.card) * 2 + 2 * U.card = 2 * Fintype.card V := by
    rw [Nat.mul_comm, ← Nat.mul_add, Nat.sub_add_cancel ‹_›]
  rw [Nat.add_mul, Nat.mul_comm d]
  omega

end

end ErdosNesetrilStrongEdge
