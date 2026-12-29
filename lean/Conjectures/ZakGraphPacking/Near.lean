import Conjectures.ZakGraphPacking.NearTools

/-!
# Maximum degree almost the order

`near`: when a vertex of `G` has degree `n - s` with `s` small compared with `n`, no vertex of `H`
has larger degree, and `e(G) + e(H) ≤ 2n + s - 6` (or `2n - 3` when `s = 2`), the graphs pack
unless each is the disjoint union of a triangle and a star.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β}

/-- The neighbours of `v` are leaves and the other vertices form disjoint cliques of order `q`. -/
structure StarCl {α : Type*} [Fintype α] (G : SimpleGraph α) (v : α) (q : ℕ) : Prop where
  leaf : ∀ x, G.Adj v x → ∀ y, G.Adj x y → y = v
  cliques : CliqueUnion G (nonN G v) q

lemma closed_of_leaf {v : α} (h : ∀ x, G.Adj v x → ∀ y, G.Adj x y → y = v) {x : α}
    (hx : x ∈ nonN G v) (y : α) (hy : G.Adj x y) : y ∈ nonN G v := by
  obtain ⟨h1, h2⟩ := mem_nonN.mp hx
  refine mem_nonN.mpr ⟨fun e => h2 (e ▸ hy.symm), fun h' => h1 (h y h' x hy.symm)⟩

lemma dIn_nonN {v : α} (h : ∀ x, G.Adj v x → ∀ y, G.Adj x y → y = v) {x : α}
    (hx : x ∈ nonN G v) : dIn G (nonN G v) x = G.degree x := by
  unfold dIn
  rw [← card_neighborFinset_eq_degree]
  congr 1; ext y
  simp only [mem_filter, mem_neighborFinset]
  exact ⟨fun h => h.2, fun h' => ⟨closed_of_leaf h hx y h', h'⟩⟩

lemma dIn_le_degree (C : Finset α) (x : α) : dIn G C x ≤ G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card fun y hy => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hy).2

/-- A set whose members all have the maximal possible degree inside it is a clique. -/
lemma adj_of_dIn {T : Finset α} {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (h : T.card ≤ dIn G T x + 1) : G.Adj x y := by
  have h6 : T.filter (fun y => G.Adj x y) = T.erase x := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨a1, a2⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨a2.ne', a1⟩
    · rw [card_erase_of_mem hx]
      unfold dIn at h
      omega
  have : y ∈ T.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  rw [← h6] at this
  exact (mem_filter.mp this).2

lemma dIn_lt {T : Finset α} {x : α} (hx : x ∈ T) : dIn G T x + 1 ≤ T.card := by
  have : T.filter (fun y => G.Adj x y) ⊆ T.erase x := fun y hy =>
    mem_erase.mpr ⟨(mem_filter.mp hy).2.ne', (mem_filter.mp hy).1⟩
  have := card_le_card this
  rw [card_erase_of_mem hx] at this
  have := card_pos.mpr ⟨x, hx⟩
  unfold dIn
  omega

/-- Two nonadjacent members of a set with a small degree sum. -/
lemma exists_nonadj {T : Finset α} (h : ∑ x ∈ T, dIn G T x < T.card * (T.card - 1)) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra hc
  push Not at hc
  have : T.card • (T.card - 1) ≤ ∑ x ∈ T, dIn G T x := card_nsmul_le_sum _ _ _ fun x hx => by
    rw [← card_erase_of_mem hx]
    exact card_le_card fun y hy => mem_filter.mpr ⟨(mem_erase.mp hy).2,
      hc x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm⟩
  rw [smul_eq_mul] at this
  omega

/-- Minimum degree two: a vertex of degree two with both neighbours of degree two. -/
lemma exists_two {b : ℕ} (hd : ∀ x, 2 ≤ H.degree x)
    (he : H.edgeFinset.card ≤ Fintype.card β + b) (hb : 16 * b < Fintype.card β) :
    ∃ x, H.degree x = 2 ∧ ∀ y, H.Adj x y → H.degree y = 2 := by
  set Big := univ.filter fun x => 2 < H.degree x with hBig
  have h1 : ∑ x, (H.degree x - 2) + ∑ _x : β, 2 = 2 * H.edgeFinset.card := by
    rw [← H.sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (hd x)
  rw [sum_const, card_univ, smul_eq_mul] at h1
  have h2 : Big.card • 1 ≤ ∑ x ∈ Big, (H.degree x - 2) :=
    card_nsmul_le_sum _ _ _ fun x hx => by have := (mem_filter.mp hx).2; omega
  have h3 : ∑ x ∈ Big, (H.degree x - 2) ≤ ∑ x, (H.degree x - 2) :=
    sum_le_sum_of_subset (subset_univ _)
  have h4 : ∑ x ∈ Big, H.degree x = ∑ x ∈ Big, (H.degree x - 2) + ∑ _x ∈ Big, 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => (Nat.sub_add_cancel (hd x)).symm
  rw [sum_const] at h4
  simp only [smul_eq_mul, mul_one] at h2 h4
  set Bad := Big ∪ Big.biUnion fun x => H.neighborFinset x
  have h5 : Bad.card ≤ Big.card + ∑ x ∈ Big, H.degree x := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
    exact sum_le_sum fun x _ => (card_neighborFinset_eq_degree _ _).le
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (s := Bad) (t := univ)
    (by rw [card_univ]; omega)
  simp only [Bad, mem_union, not_or, mem_biUnion, not_exists, not_and] at hx
  refine ⟨x, ?_, fun y hy => ?_⟩
  · have := hd x
    by_contra h
    exact hx.1 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  · have := hd y
    by_contra h
    exact hx.2 y (mem_filter.mpr ⟨mem_univ _, by omega⟩) (by simpa using hy.symm)

/-- Minimum degree two in `H` gives a packing. -/
lemma pack_two (hc : Fintype.card α = Fintype.card β) {v : α} {s t : ℕ} (hst : s ≤ t)
    (hd : ∀ x, 2 ≤ H.degree x)
    (hv : G.degree v + s = Fintype.card α) (hs : 100 * t ≤ Fintype.card α)
    (hn : 100 ≤ Fintype.card α)
    (hS : 2 * G.edgeFinset.card + 2 * s < 2 * Fintype.card α + (s - 1) * (s - 2))
    (he : G.edgeFinset.card + H.edgeFinset.card ≤ 2 * Fintype.card α + t) : Packs G H := by
  have e1 : Fintype.card β ≤ H.edgeFinset.card := by
    have h1 := card_nsmul_le_sum univ (fun x => H.degree x) 2 fun x _ => hd x
    rw [H.sum_degrees_eq_twice_card_edges, card_univ, smul_eq_mul] at h1
    omega
  have e2 := sum_nonN G v
  have e3 := card_nonN G v
  have e4 : G.degree v ≤ G.edgeFinset.card := by
    have := card_busy_single G v; omega
  obtain ⟨z1, m1, z2, m2, h12, hz⟩ := exists_nonadj (G := G) (T := nonN G v) (by
    have h1 : ∑ x ∈ nonN G v, dIn G (nonN G v) x ≤ ∑ x ∈ nonN G v, G.degree x :=
      sum_le_sum fun x _ => dIn_le_degree _ x
    have h2 : (nonN G v).card = s - 1 := by omega
    rw [h2, show s - 1 - 1 = s - 2 by omega]
    omega)
  obtain ⟨x, hx, hx2⟩ := exists_two hd (b := 2 * t) (by omega) (by omega)
  rw [← card_neighborFinset_eq_degree] at hx
  obtain ⟨y1, y2, hy, hN⟩ := card_eq_two.mp hx
  have adjx : ∀ w, H.Adj x w ↔ w = y1 ∨ w = y2 := fun w => by
    rw [← mem_neighborFinset, hN]; simp
  have x1 := (adjx y1).mpr (Or.inl rfl)
  have x2 := (adjx y2).mpr (Or.inr rfl)
  obtain ⟨a1, a2⟩ := mem_nonN.mp m1
  obtain ⟨b1, b2⟩ := mem_nonN.mp m2
  have hP : IsPP G H {(v, x), (z1, y1), (z2, y2)} := by
    refine ((IsPP.empty.insert (x := z2) (y := y2) (by simp [mem_freeL]) (by simp [mem_freeR])
      (by simp)).insert (x := z1) (y := y1) ?_ ?_ ?_).insert ?_ ?_ ?_
    · simpa [mem_freeL] using h12.symm
    · simpa [mem_freeR] using hy.symm
    · simpa using fun h : G.Adj z2 z1 => absurd h.symm hz
    · simpa [mem_freeL] using ⟨a1, b1⟩
    · simpa [mem_freeR] using ⟨x1.ne', x2.ne'⟩
    · simpa using ⟨fun h : G.Adj z1 v => absurd h.symm a2, fun h : G.Adj z2 v => absurd h.symm b2⟩
  set P : Finset (α × β) := {(v, x), (z1, y1), (z2, y2)} with hPdef
  have cP : P.card ≤ 3 := card_le_three
  have fR : ∀ a, a ∈ freeR P ↔ x ≠ a ∧ y1 ≠ a ∧ y2 ≠ a := fun a => by simp [mem_freeR, hPdef]
  have h1 := arcsL_le (G := G) (P := P) (C := {v}) (by simp [mem_freeL, hPdef]) (by simp)
  rw [sum_singleton] at h1
  have h2 := arcsR_le (H := H) (P := P) (C := ∅) (by simp) (by simp)
  rw [sum_empty, mul_zero, add_zero] at h2
  have h3 : (risks G H P ∅ ∅).card ≤ G.degree z1 + G.degree z2 := by
    have hsub : risks G H P ∅ ∅ ⊆ ((G.neighborFinset z1) ×ˢ ((H.neighborFinset y1).erase x)).image
        (fun t => ((z1, y1), t)) ∪ ((G.neighborFinset z2) ×ˢ ((H.neighborFinset y2).erase x)).image
        (fun t => ((z2, y2), t)) := by
      rintro ⟨p, a, b⟩ ht
      obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := mem_filter.mp ht
      simp only at h1 h2 h3 h4 h5
      have hb := (fR b).mp h3
      simp only [hPdef, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · rcases (adjx b).mp h5 with e | e
        exacts [absurd e.symm hb.2.1, absurd e.symm hb.2.2]
      · exact mem_union_left _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨by simpa using h4,
          mem_erase.mpr ⟨hb.1.symm, by simpa using h5⟩⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨by simpa using h4,
          mem_erase.mpr ⟨hb.1.symm, by simpa using h5⟩⟩, rfl⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)))
    · rw [card_product, card_erase_of_mem (by simpa using x1.symm), card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hx2 y1 x1]
      simp
    · rw [card_product, card_erase_of_mem (by simpa using x2.symm), card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hx2 y2 x2]
      simp
  have h4 : G.degree z1 + G.degree z2 ≤ ∑ x ∈ nonN G v, G.degree x := by
    rw [← sum_pair (f := fun x => G.degree x) h12]
    exact sum_le_sum_of_subset fun a ha => by
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
  refine average hP hc (X := ∅) (Y := ∅) (empty_subset _) (empty_subset _)
    (r := Fintype.card α - 3) (by simp; omega) ?_
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card α = q + 4 := ⟨Fintype.card α - 4, by omega⟩
  have q1 : Fintype.card α - 3 = q + 1 := by omega
  have q2 : q + 1 - 1 = q := by omega
  rw [q1, q2]
  have c1 : (arcsL G P).card ≤ 4 * t := by omega
  have c2 : (arcsR H P).card ≤ 2 * (q + 4 + 2 * t) := by omega
  have c3 : (risks G H P ∅ ∅).card ≤ 4 * t := by omega
  have c4 : 25 * (4 * t) ≤ q + 4 := by omega
  calc (arcsL G P).card * (arcsR H P).card + 2 * (risks G H P ∅ ∅).card * q
      ≤ 4 * t * (2 * (q + 4 + 2 * t)) + 2 * (4 * t) * q := by gcongr
    _ < 2 * ((q + 1) * q) := by nlinarith

set_option maxHeartbeats 1000000 in
/-- **Maximum degree almost the order.** -/
theorem near (hc : Fintype.card α = Fintype.card β) {v : α} {s : ℕ} (hs2 : 2 ≤ s)
    (hsn : 5000 * s ≤ Fintype.card α) (hv : G.degree v + s = Fintype.card α)
    (hΔ : ∀ y, H.degree y + s ≤ Fintype.card α)
    (he : G.edgeFinset.card + H.edgeFinset.card + 6 ≤ 2 * Fintype.card α + s ∨
      (s = 2 ∧ G.edgeFinset.card + H.edgeFinset.card + 3 ≤ 2 * Fintype.card α))
    (hno : ¬ Packs G H) :
    s = 4 ∧ StarCl G v 3 ∧ ∃ y, H.degree y + 4 = Fintype.card α ∧ StarCl H y 3 := by
  set n := Fintype.card α with hn
  set eG := G.edgeFinset.card with heG
  set eH := H.edgeFinset.card with heH
  have he' : eG + eH + 5 ≤ 2 * n + s := by omega
  have cS := card_nonN G v
  have eGv : G.degree v ≤ eG := by have := card_busy_single G v; omega
  -- no isolated vertices
  have h1 : ∀ x, 1 ≤ H.degree x := by
    intro x
    by_contra h
    refine hno (pack_isolated (v := v) (x := x) hc (fun w hw => h ?_) (by omega) (by omega))
    exact (H.degree_pos_iff_exists_adj x).mpr ⟨w, hw⟩
  -- a leaf
  have hleaf : ∃ x, H.degree x = 1 := by
    by_contra h
    push Not at h
    have h2 : ∀ x, 2 ≤ H.degree x := fun x => by have := h1 x; have := h x; omega
    have e1 : n ≤ eH := by
      have h1 := card_nsmul_le_sum univ (fun x => H.degree x) 2 fun x _ => h2 x
      rw [H.sum_degrees_eq_twice_card_edges, card_univ, smul_eq_mul] at h1
      omega
    refine hno (pack_two hc le_rfl h2 hv (by omega) (by omega) ?_ (by omega))
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 3 := ⟨s - 3, by omega⟩
    have : (u + 3 - 1) * (u + 3 - 2) = u * u + 3 * u + 2 := by
      rw [show u + 3 - 1 = u + 2 by omega, show u + 3 - 2 = u + 1 by omega]; ring
    rw [this]
    have : u ≤ u * u + 1 := by nlinarith [mul_self_nonneg (u - 1 : ℤ)]
    omega
  -- the vertex of `S` of minimum degree
  obtain ⟨z, hz, hmin⟩ := exists_min_image (nonN G v) (fun x => G.degree x)
    (card_pos.mp (by omega))
  obtain ⟨z1, z2⟩ := mem_nonN.mp hz
  set g := G.degree z with hg
  have leafN : ∀ x, H.degree x = 1 → ∃ y, H.Adj x y ∧ ∀ w, H.Adj x w → w = y := by
    intro x hx
    rw [← card_neighborFinset_eq_degree] at hx
    obtain ⟨y, hy⟩ := card_eq_one.mp hx
    refine ⟨y, by rw [← mem_neighborFinset, hy]; simp, fun w hw => ?_⟩
    rw [← mem_neighborFinset, hy] at hw
    simpa using hw
  have far : ∀ x y, H.Adj x y → (∀ w, H.Adj x w → w = y) → n ≤ H.degree y + g + 20 * s := by
    intro x y hxy hx
    by_contra h
    exact hno (pack_leaf (v := v) (z := z) (r := n - 1 - H.degree y - g) hc hxy hx hz (by omega)
      (by omega) (by omega))
  obtain ⟨x, hx⟩ := hleaf
  obtain ⟨y, hxy, hx⟩ := leafN x hx
  have hfar := far x y hxy hx
  have hΔy := hΔ y
  set h := H.degree y with hh
  have cT := card_nonN H y
  rw [← hc] at cT
  have eHy : h ≤ eH := by have := card_busy_single H y; omega
  set τ := (nonN H y).card with hτ
  have sT := sum_nonN H y
  have sS := sum_nonN G v
  have sTd : ∑ t ∈ nonN H y, dIn H (nonN H y) t ≤ ∑ t ∈ nonN H y, H.degree t :=
    sum_le_sum fun t _ => dIn_le_degree _ t
  have T1 : τ ≤ ∑ t ∈ nonN H y, H.degree t := by
    have := card_nsmul_le_sum (nonN H y) (fun t => H.degree t) 1 fun t _ => h1 t
    simpa using this
  have Sg : (nonN G v).card * g ≤ ∑ u ∈ nonN G v, G.degree u :=
    card_nsmul_le_sum _ _ _ hmin
  -- an independent set of size `g` finishes
  have place : (eG + eH - G.degree v - h) * 2 + 2 + g ≤ n →
      ¬ ∃ I ⊆ nonN H y, I.card = g ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b := by
    rintro hsmall ⟨I, i1, i2, i3⟩
    obtain ⟨m, m1, m2, m3⟩ := exists_map_of_indep (G := G) (z := z) i1 i2 i3
    exact hno (pack_place hc hxy hx hz m m1 m2 m3 (by omega))
  have single : 0 < τ → ∃ I ⊆ nonN H y, I.card = 1 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b := by
    intro h0
    obtain ⟨t, ht⟩ := card_pos.mp h0
    exact ⟨{t}, by simpa using ht, by simp, by simp⟩
  rcases (by omega : s = 2 ∨ s = 3 ∨ 4 ≤ s) with rfl | rfl | hs4
  · -- `s = 2`
    exfalso
    have q1 := sum_degree_le (G := G) {v, z}
    rw [sum_pair z1.symm, sum_pair z1.symm, dIn_eq_zero (x := v) (by simpa using z2),
      dIn_eq_zero (x := z) (by simpa using fun h : G.Adj z v => z2 h.symm)] at q1
    exact place (by omega) (exists_indep g _ (by omega))
  · -- `s = 3`
    exfalso
    have q0 : (nonN G v).card = 2 := by omega
    obtain ⟨a, b, hab, eS⟩ := card_eq_two.mp q0
    have ma : a ∈ nonN G v := by rw [eS]; simp
    have mb : b ∈ nonN G v := by rw [eS]; simp
    obtain ⟨a1, a2⟩ := mem_nonN.mp ma
    obtain ⟨b1, b2⟩ := mem_nonN.mp mb
    have q1 := sum_degree_le (G := G) {v, a, b}
    have dv : dIn G {v, a, b} v = 0 := dIn_eq_zero (by simpa using ⟨a2, b2⟩)
    have da : dIn G {v, a, b} a ≤ 1 := by
      refine (card_le_card (t := {b}) fun w hw => ?_).trans (by simp)
      simp only [mem_filter, mem_insert, mem_singleton] at hw ⊢
      rcases hw with ⟨rfl | rfl | rfl, h⟩
      exacts [absurd h.symm a2, absurd h G.irrefl, rfl]
    have db : dIn G {v, a, b} b ≤ 1 := by
      refine (card_le_card (t := {a}) fun w hw => ?_).trans (by simp)
      simp only [mem_filter, mem_insert, mem_singleton] at hw ⊢
      rcases hw with ⟨rfl | rfl | rfl, h⟩
      exacts [absurd h.symm b2, rfl, absurd h G.irrefl]
    have hnot : v ∉ ({a, b} : Finset α) := by simpa using ⟨a1.symm, b1.symm⟩
    rw [sum_insert hnot, sum_insert hnot, sum_pair hab, sum_pair hab] at q1
    have ga := hmin a ma
    have gb := hmin b mb
    by_cases hg1 : g = 1
    · exact place (by omega) (hg1 ▸ single (by omega))
    · by_cases hg0 : g = 0
      · exact place (by omega) ⟨∅, by simp, by simp [hg0], by simp⟩
      · exact place (by omega) (exists_indep g _ (by omega))
  -- `s ≥ 4`
  have hg176 : g ≤ 176 := by
    by_contra hcon
    have h3 : (nonN G v).card * g = (s - 3) * g + 2 * g := by
      rw [← add_mul]; congr 1; omega
    have h4 : (s - 3) * 177 ≤ (s - 3) * g := Nat.mul_le_mul_left _ (by omega)
    omega
  have T2 : ∀ t ∈ nonN H y, 2 ≤ H.degree t := by
    intro t ht
    by_contra hcon
    obtain ⟨t1, t2⟩ := mem_nonN.mp ht
    have := h1 t
    obtain ⟨y', hty, hy'⟩ := leafN t (by omega)
    have hne : y ≠ y' := fun e => t2 (e ▸ hty.symm)
    have h5 := far t y' hty hy'
    have q1 := sum_degree_le (G := H) {y, y'}
    rw [sum_pair hne, sum_pair hne] at q1
    have r1 := dIn_lt (G := H) (T := {y, y'}) (x := y) (by simp)
    have r2 := dIn_lt (G := H) (T := {y, y'}) (x := y') (by simp)
    rw [card_pair hne] at r1 r2
    omega
  have T3 : τ * 2 ≤ ∑ t ∈ nonN H y, H.degree t := card_nsmul_le_sum _ _ _ T2
  have hgs : (nonN G v).card * g + 10 ≤ 4 * s := by omega
  have hg3 : g ≤ 3 := by
    by_contra hcon
    have : (nonN G v).card * 4 ≤ (nonN G v).card * g := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsmall : (eG + eH - G.degree v - h) * 2 + 2 + g ≤ n := by omega
  have hplace := place hsmall
  clear hsmall
  have turanT : ∀ k, g = k + 1 → τ * τ ≤ k * (∑ t ∈ nonN H y, dIn H (nonN H y) t + τ) ∧
      (τ * τ = k * (∑ t ∈ nonN H y, dIn H (nonN H y) t + τ) → ∃ q, k * q = τ ∧
        CliqueUnion H (nonN H y) q) := by
    intro k hk
    have := turan (G := H) k (nonN H y) fun I hI hind => by
      by_contra hcon
      obtain ⟨J, j1, j2⟩ := exists_subset_card_eq (by omega : k + 1 ≤ I.card)
      exact hplace ⟨J, j1.trans hI, by omega, fun a ha b hb => hind a (j1 ha) b (j1 hb)⟩
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at this
    exact this
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3) with hg' | hg' | hg' | hg'
  · exact absurd ⟨∅, by simp, by simp [hg'], by simp⟩ hplace
  · exact absurd (hg' ▸ single (by omega)) hplace
  · -- `g = 2`: the exceptional pair
    have t1 := (turanT 1 hg').1
    rw [hg'] at Sg
    have hτ3 : τ ≤ 3 := by
      have h8 : τ * τ + 6 ≤ 5 * τ := by omega
      by_contra hcon
      obtain ⟨w, hw⟩ : ∃ w, τ = w + 4 := ⟨τ - 4, by omega⟩
      rw [hw, show (w + 4) * (w + 4) = w * w + 8 * w + 16 by ring] at h8
      omega
    have hτ3' : τ = 3 := by omega
    have hs : s = 4 := by omega
    have t1' : 3 * 3 ≤ 1 * (∑ t ∈ nonN H y, dIn H (nonN H y) t + 3) := by
      rw [hτ3'] at t1; exact t1
    have t3 : τ * τ = 1 * (∑ t ∈ nonN H y, dIn H (nonN H y) t + τ) := by
      rw [hτ3']; omega
    obtain ⟨q, q1, q2⟩ := (turanT 1 hg').2 t3
    have hq : q = 3 := by omega
    subst hq
    have q3 : (nonN G v).card = 3 := by omega
    have lG : ∀ x, G.Adj v x → ∀ y, G.Adj x y → y = v := leaves_of_sum (by omega)
    have lH : ∀ x, H.Adj y x → ∀ w, H.Adj x w → w = y := leaves_of_sum (by omega)
    have hd2 : ∀ u ∈ nonN G v, dIn G (nonN G v) u + 1 = 3 := by
      intro u hu
      have a1 := dIn_lt (G := G) hu
      rw [dIn_nonN lG hu] at a1 ⊢
      have := hmin u hu
      omega
    refine ⟨hs, ⟨lG, hd2, fun a ha b hb c hc _ _ hac => ?_⟩, y, by omega, lH, q2⟩
    exact adj_of_dIn ha hc hac (by rw [hd2 a ha, q3])
  · -- `g = 3`
    exfalso
    have t1 := (turanT 2 hg').1
    rw [hg'] at Sg
    have hτ6 : τ ≤ 6 := by
      have h8 : τ * τ + 12 ≤ 8 * τ := by omega
      by_contra hcon
      obtain ⟨w, hw⟩ : ∃ w, τ = w + 7 := ⟨τ - 7, by omega⟩
      rw [hw, show (w + 7) * (w + 7) = w * w + 14 * w + 49 by ring] at h8
      omega
    have hτ6' : τ = 6 := by omega
    have hs : s = 7 := by omega
    have q3 : (nonN G v).card = 6 := by omega
    have sum18 : ∑ u ∈ nonN G v, G.degree u = 18 := by omega
    have lG : ∀ x, G.Adj v x → ∀ y, G.Adj x y → y = v := leaves_of_sum (by omega)
    have d3 : ∀ u ∈ nonN G v, G.degree u = 3 := by
      have : ∑ u ∈ nonN G v, 3 = ∑ u ∈ nonN G v, G.degree u := by simp [sum18, q3]
      intro u hu
      exact ((sum_eq_sum_iff_of_le fun u hu => by have := hmin u hu; omega).mp this u hu).symm
    -- two nonadjacent neighbours of `z`
    obtain ⟨u1, hu1, u2, hu2, u12, hu⟩ : ∃ u1, G.Adj z u1 ∧ ∃ u2, G.Adj z u2 ∧ u1 ≠ u2 ∧
        ¬ G.Adj u1 u2 := by
      by_contra hcon
      push Not at hcon
      have Kc : (insert z (G.neighborFinset z)).card = 4 := by
        rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]; omega
      have Ks : insert z (G.neighborFinset z) ⊆ nonN G v := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact hz
        · exact closed_of_leaf lG hz u (by simpa using hu)
      have Kn : ∀ u, G.Adj z u → insert z ((G.neighborFinset z).erase u) = G.neighborFinset u := by
        intro u hu
        refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
        · rcases mem_insert.mp hw with rfl | hw
          · simpa using hu.symm
          · obtain ⟨w1, w2⟩ := mem_erase.mp hw
            simpa using hcon u hu w (by simpa using w2) w1.symm
        · rw [card_insert_of_notMem (by simp), card_erase_of_mem (by simpa using hu),
            card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
            d3 u (closed_of_leaf lG hz u hu)]
          omega
      obtain ⟨w, hw, hw'⟩ := exists_mem_notMem_of_card_lt_card
        (by omega : (insert z (G.neighborFinset z)).card < (nonN G v).card)
      have hsub : insert w (G.neighborFinset w) ⊆ nonN G v \ insert z (G.neighborFinset z) := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact mem_sdiff.mpr ⟨hw, hw'⟩
        · have huw : G.Adj w u := by simpa using hu
          refine mem_sdiff.mpr ⟨closed_of_leaf lG hw u huw, fun h => ?_⟩
          rcases mem_insert.mp h with rfl | h
          · exact hw' (mem_insert_of_mem (by simpa using huw.symm))
          · have h7 : G.Adj z u := by simpa using h
            have : w ∈ G.neighborFinset u := by simpa using huw.symm
            rw [← Kn u h7] at this
            exact hw' (insert_subset_insert _ (erase_subset _ _) this)
      have := card_le_card hsub
      rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, d3 w hw,
        card_sdiff_of_subset Ks] at this
      omega
    obtain ⟨u3, hu3⟩ : ∃ u3, ((G.neighborFinset z).erase u1).erase u2 = {u3} := by
      refine card_eq_one.mp ?_
      rw [card_erase_of_mem (mem_erase.mpr ⟨u12.symm, by simpa using hu2⟩),
        card_erase_of_mem (by simpa using hu1), card_neighborFinset_eq_degree]
      omega
    have hN : ∀ u, G.Adj z u → u = u1 ∨ u = u2 ∨ u = u3 := by
      intro u hu
      by_cases e1 : u = u1
      · exact Or.inl e1
      by_cases e2 : u = u2
      · exact Or.inr (Or.inl e2)
      have : u ∈ ((G.neighborFinset z).erase u1).erase u2 :=
        mem_erase.mpr ⟨e2, mem_erase.mpr ⟨e1, by simpa using hu⟩⟩
      rw [hu3] at this
      exact Or.inr (Or.inr (by simpa using this))
    have m3 : u3 ∈ ((G.neighborFinset z).erase u1).erase u2 := by rw [hu3]; simp
    simp only [mem_erase] at m3
    -- their images
    obtain ⟨t3, ht3, hd3⟩ : ∃ t ∈ nonN H y, dIn H (nonN H y) t ≤ 2 := by
      by_contra hcon
      push Not at hcon
      have := card_nsmul_le_sum (nonN H y) (fun t => dIn H (nonN H y) t) 3 fun t ht => hcon t ht
      rw [smul_eq_mul] at this
      omega
    have hW : 1 < (((nonN H y).filter fun t => ¬ H.Adj t3 t).erase t3).card := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨ht3, H.irrefl⟩)]
      have := card_filter_add_card_filter_not (s := nonN H y) fun t => H.Adj t3 t
      unfold dIn at hd3
      omega
    obtain ⟨w1, hw1, w2, hw2, w12⟩ := one_lt_card.mp hW
    simp only [mem_erase, mem_filter] at hw1 hw2
    refine hno (pack_place hc hxy hx hz
      (fun u => if u = u1 then w1 else if u = u2 then w2 else t3) (fun u _ => ?_)
      (fun u u' hu' hu'' => ?_) (fun u u' hu' hu'' huu => ?_) (by omega))
    · split_ifs
      exacts [hw1.2.1, hw2.2.1, ht3]
    · rcases hN u hu' with rfl | rfl | rfl <;> rcases hN u' hu'' with rfl | rfl | rfl <;>
        simp [u12, u12.symm, m3.1, m3.2.1, w12, w12.symm, hw1.1, hw2.1, hw1.1.symm, hw2.1.symm]
    · have f1 : ¬ H.Adj w1 t3 := fun h => hw1.2.2 h.symm
      have f2 : ¬ H.Adj w2 t3 := fun h => hw2.2.2 h.symm
      rcases hN u hu' with rfl | rfl | rfl <;> rcases hN u' hu'' with rfl | rfl | rfl
      · exact absurd huu G.irrefl
      · exact absurd huu hu
      · simpa [m3.1, m3.2.1] using f1
      · exact absurd huu.symm hu
      · exact absurd huu G.irrefl
      · simpa [m3.1, m3.2.1, u12.symm] using f2
      · simpa [m3.1, m3.2.1] using hw1.2.2
      · simpa [m3.1, m3.2.1, u12.symm] using hw2.2.2
      · exact absurd huu G.irrefl

end

end ZakGraphPacking
