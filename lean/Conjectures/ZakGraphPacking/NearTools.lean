import Conjectures.ZakGraphPacking.SizeShape
import Conjectures.ZakGraphPacking.Average
import Conjectures.ZakGraphPacking.Turan

/-!
# Tools for a vertex of almost full degree

Edge counts around a vertex, completion by isolated vertices, and the first cases of the mixed
theorem: an isolated vertex, minimum degree two, and a leaf.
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
variable {G : SimpleGraph α} {H : SimpleGraph β} {P : Finset (α × β)}

/-- The vertices other than `v` which are not adjacent to `v`. -/
def nonN (G : SimpleGraph α) (v : α) : Finset α := univ.filter fun x => x ≠ v ∧ ¬ G.Adj v x

lemma mem_nonN {v x : α} : x ∈ nonN G v ↔ x ≠ v ∧ ¬ G.Adj v x := by simp [nonN]

lemma sum_split (G : SimpleGraph α) (v : α) (f : α → ℕ) :
    ∑ x, f x = f v + ∑ x ∈ G.neighborFinset v, f x + ∑ x ∈ nonN G v, f x := by
  have h1 : (univ : Finset α) = insert v (G.neighborFinset v ∪ nonN G v) := by
    ext x; simp only [mem_univ, mem_insert, mem_union, mem_neighborFinset, mem_nonN]; tauto
  have h2 : v ∉ G.neighborFinset v ∪ nonN G v := by simp [mem_nonN]
  have h3 : Disjoint (G.neighborFinset v) (nonN G v) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (mem_nonN.mp hx').2 ((mem_neighborFinset _ _ _).mp hx)
  rw [h1, sum_insert h2, sum_union h3, add_assoc]

lemma card_nonN (G : SimpleGraph α) (v : α) :
    (nonN G v).card + G.degree v + 1 = Fintype.card α := by
  have := sum_split G v fun _ => 1
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, card_neighborFinset_eq_degree] at this
  omega

lemma sum_nonN (G : SimpleGraph α) (v : α) :
    ∑ x ∈ nonN G v, G.degree x + 2 * G.degree v ≤ 2 * G.edgeFinset.card := by
  have h1 := sum_split G v fun x => G.degree x
  rw [G.sum_degrees_eq_twice_card_edges] at h1
  have h2 : (G.neighborFinset v).card • 1 ≤ ∑ x ∈ G.neighborFinset v, G.degree x :=
    card_nsmul_le_sum _ _ _ fun x hx =>
      (G.degree_pos_iff_exists_adj x).mpr ⟨v, ((mem_neighborFinset _ _ _).mp hx).symm⟩
  rw [card_neighborFinset_eq_degree, smul_eq_mul, mul_one] at h2
  omega

/-- When the degree sum of the nonneighbours is as large as possible, the neighbours are leaves. -/
lemma leaves_of_sum {v : α}
    (h : 2 * G.edgeFinset.card ≤ ∑ x ∈ nonN G v, G.degree x + 2 * G.degree v) :
    ∀ x, G.Adj v x → ∀ y, G.Adj x y → y = v := by
  have h1 := sum_split G v fun x => G.degree x
  rw [G.sum_degrees_eq_twice_card_edges] at h1
  intro x hx y hy
  by_contra hne
  have h2 : ∑ x ∈ G.neighborFinset v, 1 < ∑ x ∈ G.neighborFinset v, G.degree x := by
    refine sum_lt_sum (fun x hx => (G.degree_pos_iff_exists_adj x).mpr
      ⟨v, ((mem_neighborFinset _ _ _).mp hx).symm⟩) ⟨x, by simpa using hx, ?_⟩
    rw [← card_neighborFinset_eq_degree]
    exact one_lt_card.mpr ⟨y, by simpa using hy, v, by simpa using hx.symm, hne⟩
  rw [sum_const, card_neighborFinset_eq_degree, smul_eq_mul, mul_one] at h2
  omega

lemma degree_eq_dIn (C : Finset α) (x : α) : G.degree x = dIn G C x + dIn G (univ.filter (· ∉ C)) x := by
  unfold dIn
  rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
  · congr 1; ext y; simp only [mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
    tauto
  · rw [Finset.disjoint_left]
    intro y hy hy'
    exact (mem_filter.mp (mem_filter.mp hy').1).2 (mem_filter.mp hy).1

lemma cross_eq (C : Finset α) : ∑ a ∈ C, dIn G (univ.filter (· ∉ C)) a = cross G C := by
  unfold cross dIn
  simp only [card_filter _ (univ.filter (· ∉ C)), card_filter _ C]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm]

/-- Twice the degree sum over `C` is at most twice the number of edges plus the degree sum inside
`C`, even after adding the degrees among the vertices outside `C`. -/
lemma sum_degree_le (C : Finset α) :
    2 * ∑ a ∈ C, G.degree a + ∑ x ∈ univ.filter (· ∉ C), dIn G (univ.filter (· ∉ C)) x =
      2 * G.edgeFinset.card + ∑ a ∈ C, dIn G C a := by
  have h1 := two_mul_edges G C
  have h2 := cross_eq (G := G) C
  have h3 : ∑ a ∈ C, G.degree a = ∑ a ∈ C, dIn G C a + cross G C := by
    rw [← h2, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => degree_eq_dIn C a
  have h4 : ∑ a ∈ C, dIn G C a = ∑ a ∈ C, (C.filter fun b => G.Adj a b).card := rfl
  have h5 : ∑ x ∈ univ.filter (· ∉ C), dIn G (univ.filter (· ∉ C)) x =
    ∑ x ∈ univ.filter (· ∉ C), ((univ.filter (· ∉ C)).filter fun y => G.Adj x y).card := rfl
  omega

lemma dIn_eq_zero {C : Finset α} {x : α} (h : ∀ y ∈ C, ¬ G.Adj x y) : dIn G C x = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hy => h y hy)

lemma card_arcsL (P : Finset (α × β)) :
    (arcsL G P).card = ∑ x ∈ freeL P, dIn G (freeL P) x := by
  have : arcsL G P = (freeL P).biUnion fun x =>
      ((freeL P).filter fun y => G.Adj x y).image fun y => (x, y) := by
    ext ⟨a, b⟩
    simp only [arcsL, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨a, h1, b, ⟨h2, h3⟩, rfl, rfl⟩
    · rintro ⟨_, h1, _, ⟨h2, h3⟩, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
  rw [this, card_biUnion]
  · exact sum_congr rfl fun x _ => card_image_of_injective _ fun a b e => congrArg Prod.snd e
  · intro x _ y _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨a, -, rfl⟩ := mem_image.mp hp
    obtain ⟨b, -, e⟩ := mem_image.mp hp'
    exact hne (congrArg Prod.fst e).symm

lemma arcsL_le {C : Finset α} (hC : ∀ x ∈ C, x ∉ freeL P) (hi : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) :
    (arcsL G P).card + 2 * ∑ a ∈ C, G.degree a ≤ 2 * G.edgeFinset.card := by
  have h1 := sum_degree_le (G := G) C
  rw [sum_eq_zero (s := C) fun a ha => dIn_eq_zero (hi a ha)] at h1
  have hsub : freeL P ⊆ univ.filter (· ∉ C) := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, fun h => hC x h hx⟩
  have h2 : (arcsL G P).card ≤ ∑ x ∈ univ.filter (· ∉ C), dIn G (univ.filter (· ∉ C)) x := by
    rw [card_arcsL]
    exact (sum_le_sum fun x _ => dIn_mono hsub x).trans (sum_le_sum_of_subset hsub)
  omega

lemma card_arcsR (P : Finset (α × β)) : (arcsR H P).card = (arcsL H (flip P)).card := by
  unfold arcsR arcsL
  rw [freeL_flip]

lemma arcsR_le {C : Finset β} (hC : ∀ x ∈ C, x ∉ freeR P) (hi : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y) :
    (arcsR H P).card + 2 * ∑ a ∈ C, H.degree a ≤ 2 * H.edgeFinset.card := by
  rw [card_arcsR]
  exact arcsL_le (by rwa [freeL_flip]) hi

/-- Completion when the vertices that can clash are few: they are matched to vertices that cannot
clash. -/
lemma finish_gen (h : IsPP G H P) (hc : Fintype.card α = Fintype.card β) (A : Finset α)
    (B : Finset β) (h1 : ∀ x ∈ freeL P, ∀ y ∈ freeL P, G.Adj x y → x ∈ A)
    (h2 : ∀ x ∈ freeR P, ∀ y ∈ freeR P, H.Adj x y → x ∈ B)
    (h3 : ∀ p ∈ P, ∀ x ∈ freeL P, ∀ y ∈ freeR P, G.Adj p.1 x → H.Adj p.2 y → x ∈ A ∧ y ∈ B)
    (hn : A.card + B.card + P.card ≤ Fintype.card α) : Packs G H := by
  have c1 := h.card_freeR
  have c2 : (freeR P).card ≤ (freeR P \ B).card + B.card := card_le_card_sdiff_add_card
  obtain ⟨f, hf, hf'⟩ := exists_equiv h hc (A := A ∩ freeL P) (B := freeR P \ B)
    inter_subset_right sdiff_subset
    (by have := card_le_card (inter_subset_left : A ∩ freeL P ⊆ A); omega)
  have hfree : ∀ x ∈ freeL P, f x ∈ freeR P := fun x hx => mem_freeR.mpr fun p hp e =>
    mem_freeL.mp hx p hp (f.injective ((hf p hp).trans e))
  have key : ∀ x y, x ∉ freeL P → G.Adj x y → ¬ H.Adj (f x) (f y) := by
    intro x y hx hxy hadj
    obtain ⟨x', hx'⟩ := not_mem_freeL.mp hx
    have ex : f x = x' := hf _ hx'
    by_cases hy : y ∈ freeL P
    · rw [ex] at hadj
      obtain ⟨a1, a2⟩ := h3 _ hx' y hy _ (hfree y hy) hxy hadj
      exact (mem_sdiff.mp (hf' y (mem_inter.mpr ⟨a1, hy⟩))).2 a2
    · obtain ⟨y', hy'⟩ := not_mem_freeL.mp hy
      have ey : f y = y' := hf _ hy'
      rw [ex, ey] at hadj
      exact h.no_clash _ hx' _ hy' hxy hadj
  refine ⟨f, fun x y hxy hadj => ?_⟩
  by_cases hx : x ∈ freeL P
  · by_cases hy : y ∈ freeL P
    · exact (mem_sdiff.mp (hf' x (mem_inter.mpr ⟨h1 x hx y hy hxy, hx⟩))).2
        (h2 _ (hfree x hx) _ (hfree y hy) hadj)
    · exact key y x hy hxy.symm hadj.symm
  · exact key x y hx hxy hadj

lemma card_busy_single (G : SimpleGraph α) (v : α) :
    (busy G {v}).card + 2 * G.degree v ≤ 2 * G.edgeFinset.card := by
  have h1 := sum_degree_le (G := G) {v}
  rw [sum_singleton, sum_singleton, dIn_eq_zero (by simp)] at h1
  have h2 : (busy G {v}).card ≤ ∑ x ∈ univ.filter (· ∉ ({v} : Finset α)),
      dIn G (univ.filter (· ∉ ({v} : Finset α))) x := by
    have h3 : busy G {v} ⊆ univ.filter (· ∉ ({v} : Finset α)) := fun x hx =>
      mem_filter.mpr ⟨mem_univ _, (mem_busy.mp hx).1⟩
    refine le_trans ?_ (sum_le_sum_of_subset h3)
    rw [card_eq_sum_ones]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨-, y, hy, hxy⟩ := mem_busy.mp hx
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, hxy⟩⟩
  omega

variable {v z : α} {x y : β} {n s : ℕ}

/-- The product of two edge counts with sum at most `c`. -/
lemma arcs_mul_lt {a b r : ℕ} (h : 10 * (a + b) ≤ 11 * r) (hr : 6 ≤ r) :
    (2 * a) * (2 * b) < 2 * (r * (r - 1)) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  zify at h hr ⊢
  nlinarith [sq_nonneg (a - b : ℤ), mul_self_le_mul_self (by positivity : (0 : ℤ) ≤ 10 * (a + b)) h]

/-- An isolated vertex of `H` gives a packing. -/
lemma pack_isolated (hc : Fintype.card α = Fintype.card β)
    (hx : ∀ w, ¬ H.Adj x w) (hn : 7 ≤ Fintype.card α)
    (he : 10 * (G.edgeFinset.card + H.edgeFinset.card) + 11 ≤
      11 * Fintype.card α + 10 * G.degree v) : Packs G H := by
  have hP : IsPP G H {(v, x)} := ⟨by simp, by simp, by simp⟩
  have h1 := arcsL_le (G := G) (P := {(v, x)}) (C := {v}) (by simp [mem_freeL]) (by simp)
  rw [sum_singleton] at h1
  have h2 := arcsR_le (H := H) (P := {(v, x)}) (C := ∅) (by simp) (by simp)
  have h3 : risks G H {(v, x)} ∅ ∅ = ∅ := by
    refine filter_eq_empty_iff.mpr fun t _ ⟨h1, _, _, _, h2, _⟩ => ?_
    rw [mem_singleton] at h1
    rw [h1] at h2
    exact hx _ h2
  refine average hP hc (empty_subset _) (empty_subset _) (r := Fintype.card α - 1)
    (by simp; omega) ?_
  rw [h3, card_empty, mul_zero, zero_mul, add_zero]
  have h4 := arcs_mul_lt (a := G.edgeFinset.card - G.degree v) (b := H.edgeFinset.card)
    (r := Fintype.card α - 1) (by omega) (by omega)
  refine lt_of_le_of_lt (Nat.mul_le_mul ?_ ?_) h4
  · omega
  · simpa using h2

/-- A leaf `x` of `H` at a vertex `y` of moderate degree gives a packing. -/
lemma pack_leaf (hc : Fintype.card α = Fintype.card β) (hxy : H.Adj x y)
    (hx : ∀ w, H.Adj x w → w = y) (hz : z ∈ nonN G v) {r : ℕ} (hr : 6 ≤ r)
    (hn : r + 1 + H.degree y + G.degree z = Fintype.card α)
    (he : 10 * (G.edgeFinset.card + H.edgeFinset.card) ≤
      11 * r + 10 * (G.degree v + G.degree z + H.degree y)) : Packs G H := by
  obtain ⟨z1, z2⟩ := mem_nonN.mp hz
  have hP : IsPP G H {(v, x), (z, y)} := by
    refine (IsPP.empty.insert (x := z) (y := y) (by simp [mem_freeL]) (by simp [mem_freeR])
      (by simp)).insert ?_ ?_ ?_
    · simpa [mem_freeL] using z1
    · simpa [mem_freeR] using hxy.ne'
    · simpa using fun h : G.Adj z v => absurd h.symm z2
  set P : Finset (α × β) := {(v, x), (z, y)} with hPdef
  have cP : P.card = 2 := card_pair fun e => z1 (congrArg Prod.fst e).symm
  have fL : ∀ a, a ∈ freeL P ↔ v ≠ a ∧ z ≠ a := fun a => by simp [mem_freeL, hPdef]
  have fR : ∀ a, a ∈ freeR P ↔ x ≠ a ∧ y ≠ a := fun a => by simp [mem_freeR, hPdef]
  have h1 := arcsL_le (G := G) (P := P) (C := {v, z}) (fun a ha h => by
      rw [fL] at h; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [h.1 rfl, h.2 rfl])
    (fun a ha b hb h => by
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [G.irrefl h, z2 h, z2 h.symm, G.irrefl h])
  rw [sum_pair z1.symm] at h1
  have h2 := arcsR_le (H := H) (P := P) (C := {y}) (fun a ha h => by
      rw [fR] at h; rw [mem_singleton] at ha
      exact h.2 ha.symm) (by simp)
  rw [sum_singleton] at h2
  set X := G.neighborFinset z with hX
  set Y := (H.neighborFinset y).erase x with hY
  have cY : Y.card + 1 = H.degree y := by
    rw [hY, card_erase_add_one (by simpa using hxy.symm), card_neighborFinset_eq_degree]
  have cX : X.card = G.degree z := card_neighborFinset_eq_degree _ _
  have h3 : risks G H P X Y = ∅ := by
    refine filter_eq_empty_iff.mpr fun t _ ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
    simp only [hPdef, mem_insert, mem_singleton] at h1
    rcases h1 with e | e
    · rw [e] at h5
      exact ((fR _).mp h3).2 (hx _ h5).symm
    · rw [e] at h4 h5
      exact h6 ⟨by simpa [hX] using h4, mem_erase.mpr ⟨((fR _).mp h3).1.symm, by simpa using h5⟩⟩
  refine average hP hc (X := X) (Y := Y) (r := r) (fun a ha => ?_) (fun a ha => ?_)
    (by omega) ?_
  · have ha : G.Adj z a := by simpa [hX] using ha
    exact (fL a).mpr ⟨fun e => z2 (e ▸ ha.symm), ha.ne⟩
  · obtain ⟨a1, a2⟩ := mem_erase.mp ha
    exact (fR a).mpr ⟨a1.symm, ((mem_neighborFinset _ _ _).mp a2).ne⟩
  · rw [h3, card_empty, mul_zero, zero_mul, add_zero]
    have h4 := arcs_mul_lt (a := G.edgeFinset.card - (G.degree v + G.degree z))
      (b := H.edgeFinset.card - H.degree y) (r := r) (by omega) hr
    refine lt_of_le_of_lt (Nat.mul_le_mul ?_ ?_) h4 <;> omega

/-- The final placement: the neighbours of `z` go to nonneighbours of `y`. -/
lemma pack_map (hxy : H.Adj x y)
    (hx : ∀ w, H.Adj x w → w = y) (hz : z ∈ nonN G v) (m : α → β)
    (m1 : ∀ u, G.Adj z u → m u ∈ nonN H y) (m2 : ∀ u u', G.Adj z u → G.Adj z u' → m u = m u' → u = u')
    (m3 : ∀ u u', G.Adj z u → G.Adj z u' → G.Adj u u' → ¬ H.Adj (m u) (m u')) :
    ∃ P : Finset (α × β), IsPP G H P ∧ P.card ≤ 2 + G.degree z ∧ (v, x) ∈ P ∧ (z, y) ∈ P ∧
      (∀ u, G.Adj z u → (u, m u) ∈ P) ∧ ∀ p ∈ P, p = (v, x) ∨ p = (z, y) ∨
        (G.Adj z p.1 ∧ p.2 = m p.1) := by
  obtain ⟨z1, z2⟩ := mem_nonN.mp hz
  set P := insert (v, x) (insert (z, y) ((G.neighborFinset z).image fun u => (u, m u))) with hP
  have hmem : ∀ p, p ∈ P ↔ p = (v, x) ∨ p = (z, y) ∨ (G.Adj z p.1 ∧ p.2 = m p.1) := by
    intro p
    rw [hP, mem_insert, mem_insert, mem_image]
    refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨u, hu, rfl⟩; exact ⟨by simpa using hu, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨p.1, by simpa using h1, by rw [← h2]⟩
  have a1 : ∀ u, G.Adj z u → u ≠ v := fun u h e => z2 (e ▸ h.symm)
  have a2 : ∀ u, G.Adj z u → m u ≠ y ∧ ¬ H.Adj y (m u) := fun u h => mem_nonN.mp (m1 u h)
  have a3 : ∀ u, G.Adj z u → m u ≠ x := fun u h e => (a2 u h).2 (e ▸ hxy.symm)
  have a4 : ∀ u, G.Adj z u → ¬ H.Adj x (m u) := fun u h e => (a2 u h).1 (hx _ e)
  refine ⟨P, ⟨?_, ?_, ?_⟩, ?_, (hmem _).mpr (Or.inl rfl), (hmem _).mpr (Or.inr (Or.inl rfl)),
    fun u hu => (hmem _).mpr (Or.inr (Or.inr ⟨hu, rfl⟩)), fun p hp => (hmem p).mp hp⟩
  · intro p hp q hq e
    rcases (hmem p).mp hp with rfl | rfl | ⟨h1, h2⟩ <;>
      rcases (hmem q).mp hq with rfl | rfl | ⟨h3, h4⟩
    · rfl
    · exact absurd e.symm z1
    · exact absurd e.symm (a1 _ h3)
    · exact absurd e z1
    · rfl
    · exact absurd e h3.ne
    · exact absurd e (a1 _ h1)
    · exact absurd e h1.ne'
    · exact Prod.ext e (by rw [h2, h4, e])
  · intro p hp q hq e
    rcases (hmem p).mp hp with rfl | rfl | ⟨h1, h2⟩ <;>
      rcases (hmem q).mp hq with rfl | rfl | ⟨h3, h4⟩
    · rfl
    · exact absurd e hxy.ne
    · exact absurd (h4.symm.trans e.symm) (a3 _ h3)
    · exact absurd e hxy.ne'
    · rfl
    · exact absurd (h4.symm.trans e.symm) (a2 _ h3).1
    · exact absurd (h2.symm.trans e) (a3 _ h1)
    · exact absurd (h2.symm.trans e) (a2 _ h1).1
    · exact Prod.ext (m2 _ _ h1 h3 (by rw [← h2, ← h4, e])) e
  · intro p hp q hq e
    rcases (hmem p).mp hp with rfl | rfl | ⟨h1, h2⟩ <;>
      rcases (hmem q).mp hq with rfl | rfl | ⟨h3, h4⟩
    · exact H.irrefl
    · exact absurd e z2
    · rw [h4]; exact a4 _ h3
    · exact absurd e.symm z2
    · exact H.irrefl
    · rw [h4]; exact (a2 _ h3).2
    · rw [h2]; exact fun h => a4 _ h1 h.symm
    · rw [h2]; exact fun h => (a2 _ h1).2 h.symm
    · rw [h2, h4]; exact m3 _ _ h1 h3 e
  · refine (card_insert_le _ _).trans ?_
    have h1 := card_insert_le (z, y) ((G.neighborFinset z).image fun u => (u, m u))
    have h2 := card_image_le (s := G.neighborFinset z) (f := fun u => (u, m u))
    rw [card_neighborFinset_eq_degree] at h2
    omega

lemma pack_place (hc : Fintype.card α = Fintype.card β) (hxy : H.Adj x y)
    (hx : ∀ w, H.Adj x w → w = y) (hz : z ∈ nonN G v) (m : α → β)
    (m1 : ∀ u, G.Adj z u → m u ∈ nonN H y) (m2 : ∀ u u', G.Adj z u → G.Adj z u' → m u = m u' → u = u')
    (m3 : ∀ u u', G.Adj z u → G.Adj z u' → G.Adj u u' → ¬ H.Adj (m u) (m u'))
    (hn : 2 * (G.edgeFinset.card + H.edgeFinset.card) + 2 + G.degree z ≤
      Fintype.card α + 2 * (G.degree v + H.degree y)) : Packs G H := by
  obtain ⟨z1, z2⟩ := mem_nonN.mp hz
  obtain ⟨P, hP, cP, p1, p2, p3, p4⟩ := pack_map hxy hx hz m m1 m2 m3
  have fv : ∀ a ∈ freeL P, a ≠ v := fun a ha e => mem_freeL.mp ha _ p1 e.symm
  have fy : ∀ a ∈ freeR P, a ≠ y := fun a ha e => mem_freeR.mp ha _ p2 e.symm
  have b1 := card_busy_single G v
  have b2 := card_busy_single H y
  refine finish_gen hP hc (busy G {v}) (busy H {y}) (fun a ha b hb hab => ?_)
    (fun a ha b hb hab => ?_) (fun p hp a ha b hb h1 h2 => ?_) (by omega)
  · exact mem_busy.mpr ⟨by simpa using fv a ha, b, by simpa using fv b hb, hab⟩
  · exact mem_busy.mpr ⟨by simpa using fy a ha, b, by simpa using fy b hb, hab⟩
  · rcases p4 p hp with rfl | rfl | ⟨h3, h4⟩
    · exact absurd (hx _ h2) (fy b hb)
    · exact absurd rfl (mem_freeL.mp ha _ (p3 a h1))
    · refine ⟨mem_busy.mpr ⟨by simpa using fv a ha, p.1, ?_, h1.symm⟩,
        mem_busy.mpr ⟨by simpa using fy b hb, p.2, ?_, h2.symm⟩⟩
      · rw [mem_singleton]; exact fun e => z2 (e ▸ h3.symm)
      · rw [mem_singleton, h4]; exact (mem_nonN.mp (m1 _ h3)).1

/-- The placement when the nonneighbours of `y` contain an independent set of the right size. -/
lemma exists_map_of_indep {I : Finset β} (hI : I ⊆ nonN H y) (hc : I.card = G.degree z)
    (hi : ∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) : ∃ m : α → β, (∀ u, G.Adj z u → m u ∈ nonN H y) ∧
      (∀ u u', G.Adj z u → G.Adj z u' → m u = m u' → u = u') ∧
        ∀ u u', G.Adj z u → G.Adj z u' → G.Adj u u' → ¬ H.Adj (m u) (m u') := by
  let e : G.neighborFinset z ≃ I := equivOfCardEq (by rw [card_neighborFinset_eq_degree, hc])
  refine ⟨fun u => if h : u ∈ G.neighborFinset z then (e ⟨u, h⟩).1 else y, fun u hu => ?_,
    fun u u' hu hu' h => ?_, fun u u' hu hu' _ => ?_⟩
  · have h1 : u ∈ G.neighborFinset z := by simpa using hu
    simp only [dite_eq_left h1]
    exact hI (e ⟨u, h1⟩).2
  · have h1 : u ∈ G.neighborFinset z := by simpa using hu
    have h2 : u' ∈ G.neighborFinset z := by simpa using hu'
    simp only [dite_eq_left h1, dite_eq_left h2] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · have h1 : u ∈ G.neighborFinset z := by simpa using hu
    have h2 : u' ∈ G.neighborFinset z := by simpa using hu'
    simp only [dite_eq_left h1, dite_eq_left h2]
    exact hi _ (e ⟨u, h1⟩).2 _ (e ⟨u', h2⟩).2

end

end ZakGraphPacking
