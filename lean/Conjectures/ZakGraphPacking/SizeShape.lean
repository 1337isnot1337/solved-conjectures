import Conjectures.ZakGraphPacking.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The exceptional pairs of the size theorem

`SizeExc G H` is the structure of the extremal pairs. `not_packs_of_sizeExc` shows that they do
not pack, and `size_end` shows that a pair close to this structure packs unless it has it exactly.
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

/-- `C` is an independent set of `c` centers, every other vertex is adjacent to exactly `j`
centers, and there are no further edges. -/
structure IsHub {α : Type*} (G : SimpleGraph α) (C : Finset α) (c j : ℕ) : Prop where
  card : C.card = c
  indep : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y
  reg : ∀ x ∉ C, (C.filter fun a => G.Adj x a).card = j
  out : ∀ x ∉ C, ∀ y ∉ C, ¬ G.Adj x y

/-- The exceptional pairs of the size theorem: three centers and all other vertices joined to
exactly two of them, against two disjoint stars, where opposite centers have degree sum at least
the order. -/
def SizeExc (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ A : Finset α, ∃ B : Finset β, IsHub G A 3 2 ∧ IsHub H B 2 1 ∧
    ∀ a ∈ A, ∀ b ∈ B, Fintype.card α ≤ G.degree a + H.degree b

lemma degree_add_le_of_match {f : α ≃ β} (hf : ∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y)) (a : α) :
    G.degree a + H.degree (f a) + 1 ≤ Fintype.card α := by
  have h1 : Disjoint (G.neighborFinset a) ((H.neighborFinset (f a)).image f.symm) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    rw [mem_neighborFinset] at hx hy
    exact hf _ _ hx (by simpa using hy)
  have h2 : a ∉ G.neighborFinset a ∪ (H.neighborFinset (f a)).image f.symm := by
    rw [mem_union, not_or]
    refine ⟨by simp, fun h => ?_⟩
    obtain ⟨y, hy, e⟩ := mem_image.mp h
    rw [Equiv.symm_apply_eq] at e
    subst e
    simp at hy
  have h3 := card_le_univ (insert a (G.neighborFinset a ∪ (H.neighborFinset (f a)).image f.symm))
  rw [card_insert_of_notMem h2, card_union_of_disjoint h1,
    card_image_of_injective _ f.symm.injective, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at h3
  exact h3

/-- The exceptional pairs do not pack. -/
theorem not_packs_of_sizeExc (h : SizeExc G H) : ¬ Packs G H := by
  obtain ⟨A, B, hA, hB, hd⟩ := h
  rintro ⟨f, hf⟩
  have h1 : ∀ a ∈ A, f a ∉ B := fun a ha hb => by
    have := hd a ha _ hb
    have := degree_add_le_of_match hf a
    omega
  have h2 : ∀ a ∈ A, ∃ b ∈ B, H.Adj (f a) b := fun a ha => by
    have := hB.reg _ (h1 a ha)
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (B.filter fun b => H.Adj (f a) b).card)
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have : Nonempty β := by
    obtain ⟨b, -⟩ := card_pos.mp (by rw [hB.card]; omega : 0 < B.card)
    exact ⟨b⟩
  choose! g g1 g2 using h2
  obtain ⟨a, ha, a', ha', hne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [hA.card, hB.card]; omega : B.card < A.card) (f := g) g1
  set u := f.symm (g a) with hu
  have fu : f u = g a := by simp [hu]
  have hu' : u ∉ A := fun h => h1 u h (by rw [fu]; exact g1 a ha)
  have n1 : ¬ G.Adj u a := fun h => hf _ _ h.symm (by rw [fu]; exact g2 a ha)
  have n2 : ¬ G.Adj u a' := fun h => hf _ _ h.symm (by rw [fu, e]; exact g2 a' ha')
  have h3 := hA.reg u hu'
  have h4 : (A.filter fun b => G.Adj u b) ⊆ (A.erase a).erase a' := fun b hb => by
    obtain ⟨h5, h6⟩ := mem_filter.mp hb
    exact mem_erase.mpr ⟨fun e => n2 (e ▸ h6), mem_erase.mpr ⟨fun e => n1 (e ▸ h6), h5⟩⟩
  have h5 := card_le_card h4
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, ha'⟩), card_erase_of_mem ha, hA.card] at h5
  omega

/-- Completion using one class `Cl` of free vertices of the first graph with no free neighbours:
it receives all free vertices of the second graph which could cause a clash. -/
lemma finish_one (h : IsPP G H P) (hc : Fintype.card α = Fintype.card β) {Cl : Finset α}
    {R : Finset β} (hCl : Cl ⊆ freeL P) (hR : R ⊆ freeR P) (hcard : R.card ≤ Cl.card)
    (h1 : ∀ x ∈ Cl, ∀ y ∈ freeL P, ¬ G.Adj x y)
    (h2 : ∀ x ∈ freeR P, ∀ y ∈ freeR P, H.Adj x y → x ∈ R)
    (h3 : ∀ p ∈ P, ∀ x ∈ freeL P, ∀ y ∈ freeR P, G.Adj p.1 x → H.Adj p.2 y → y ∈ R ∧ x ∉ Cl) :
    Packs G H := by
  obtain ⟨g, g1, g2⟩ := exists_equiv h.flip hc.symm (A := R) (B := Cl) (by simpa using hR)
    (by simpa using hCl) hcard
  have g1' : ∀ p ∈ P, g.symm p.1 = p.2 := fun p hp => by
    rw [Equiv.symm_apply_eq]
    exact (g1 (p.2, p.1) (by simpa using hp)).symm
  have hfree : ∀ x ∈ freeL P, g.symm x ∈ freeR P := fun x hx => mem_freeR.mpr fun p hp e => by
    rw [← g1' p hp] at e
    exact mem_freeL.mp hx p hp (g.symm.injective e)
  have key : ∀ x y, x ∉ freeL P → G.Adj x y → ¬ H.Adj (g.symm x) (g.symm y) := by
    intro x y hx hxy hadj
    obtain ⟨x', hx'⟩ := not_mem_freeL.mp hx
    have ex : g.symm x = x' := g1' _ hx'
    by_cases hy : y ∈ freeL P
    · rw [ex] at hadj
      have := h3 _ hx' y hy _ (hfree y hy) hxy hadj
      exact this.2 (by simpa using g2 _ this.1)
    · obtain ⟨y', hy'⟩ := not_mem_freeL.mp hy
      have ey : g.symm y = y' := g1' _ hy'
      rw [ex, ey] at hadj
      exact h.no_clash _ hx' _ hy' hxy hadj
  refine ⟨g.symm, fun x y hxy hadj => ?_⟩
  by_cases hx : x ∈ freeL P
  · by_cases hy : y ∈ freeL P
    · have := g2 _ (h2 _ (hfree x hx) _ (hfree y hy) hadj)
      rw [Equiv.apply_symm_apply] at this
      exact h1 x this y hy hxy
    · exact key y x hy hxy.symm hadj.symm
  · exact key x y hx hxy hadj

/-- The number of edges between `C` and the other vertices, counted from outside. -/
def cross (G : SimpleGraph α) (C : Finset α) : ℕ :=
  ∑ x ∈ univ.filter (· ∉ C), (C.filter fun a => G.Adj x a).card

lemma two_mul_edges (G : SimpleGraph α) (C : Finset α) :
    2 * G.edgeFinset.card = 2 * cross G C + ∑ a ∈ C, (C.filter fun b => G.Adj a b).card +
      ∑ x ∈ univ.filter (· ∉ C), ((univ.filter (· ∉ C)).filter fun y => G.Adj x y).card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  have h1 : ∀ x, G.degree x = (C.filter fun b => G.Adj x b).card +
      ((univ.filter (· ∉ C)).filter fun y => G.Adj x y).card := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
    · congr 1; ext y; simp only [mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro y hy hy'
      exact (mem_filter.mp (mem_filter.mp hy').1).2 (mem_filter.mp hy).1
  have h2 : ∑ a ∈ C, ((univ.filter (· ∉ C)).filter fun y => G.Adj a y).card = cross G C := by
    unfold cross
    simp only [card_filter _ (univ.filter (· ∉ C)), card_filter _ C]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm]
  have h3 : ∑ x, G.degree x = ∑ x ∈ C, G.degree x + ∑ x ∈ univ.filter (· ∉ C), G.degree x := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ C)]
    congr 2; ext; simp
  rw [h3, sum_congr rfl fun x _ => h1 x, sum_congr (s₁ := univ.filter (· ∉ C)) rfl fun x _ => h1 x,
    sum_add_distrib, sum_add_distrib, h2]
  unfold cross
  ring

lemma cross_ge {C : Finset α} {j : ℕ} (h : ∀ x ∉ C, j ≤ (C.filter fun a => G.Adj x a).card) :
    j * Fintype.card α ≤ cross G C + j * C.card := by
  have h1 : (univ.filter (· ∉ C)).card * j ≤ cross G C :=
    card_nsmul_le_sum _ _ _ fun x hx => h x (mem_filter.mp hx).2
  have h2 : (univ.filter (· ∉ C)).card + C.card = Fintype.card α := by
    rw [filter_not, filter_mem_eq_inter, univ_inter, ← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  rw [← h2]
  linarith [mul_comm j (univ.filter (· ∉ C)).card, mul_add j (univ.filter (· ∉ C)).card C.card]

/-- Equality in the edge count forces the structure. -/
lemma isHub_of_edges {C : Finset α} {c j : ℕ} (hC : C.card = c)
    (h : ∀ x ∉ C, j ≤ (C.filter fun a => G.Adj x a).card)
    (he : G.edgeFinset.card + j * c ≤ j * Fintype.card α) : IsHub G C c j := by
  have h1 := two_mul_edges G C
  have h2 := cross_ge h
  rw [hC] at h2
  have h3 : ∑ a ∈ C, (C.filter fun b => G.Adj a b).card = 0 := by omega
  have h4 : ∑ x ∈ univ.filter (· ∉ C),
      ((univ.filter (· ∉ C)).filter fun y => G.Adj x y).card = 0 := by omega
  have h5 : (univ.filter (· ∉ C)).card + C.card = Fintype.card α := by
    rw [filter_not, filter_mem_eq_inter, univ_inter, ← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  refine ⟨hC, fun x hx y hy hxy => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have := sum_eq_zero_iff.mp h3 x hx
    exact (filter_eq_empty_iff.mp (card_eq_zero.mp this)) hy hxy
  · have h6 : ∑ x ∈ univ.filter (· ∉ C), j = ∑ x ∈ univ.filter (· ∉ C),
        (C.filter fun a => G.Adj x a).card := by
      rw [sum_const, smul_eq_mul]
      have e : cross G C = ∑ x ∈ univ.filter (· ∉ C), (C.filter fun a => G.Adj x a).card := rfl
      rw [← e]
      have : j * Fintype.card α = (univ.filter (· ∉ C)).card * j + j * c := by
        rw [← h5, hC]; ring
      omega
    exact ((sum_eq_sum_iff_of_le fun x hx => h x (mem_filter.mp hx).2).mp h6 x
      (mem_filter.mpr ⟨mem_univ _, hx⟩)).symm
  · have := sum_eq_zero_iff.mp h4 x (mem_filter.mpr ⟨mem_univ _, hx⟩)
    exact (filter_eq_empty_iff.mp (card_eq_zero.mp this)) (mem_filter.mpr ⟨mem_univ _, hy⟩) hxy

/-- The pairs that satisfy the first two structural conditions pack when two opposite centers have
degree sum at most `n - 1`. -/
lemma packs_of_hub {A : Finset α} {B : Finset β} (hc : Fintype.card α = Fintype.card β)
    (hA : IsHub G A 3 2) (hB : IsHub H B 2 1) {a : α} {b : β} (ha : a ∈ A) (hb : b ∈ B)
    (hd : G.degree a + H.degree b + 1 ≤ Fintype.card α) (h2 : 2 ≤ H.degree b) : Packs G H := by
  have hA' : (A.erase a).card = 2 := by rw [card_erase_of_mem ha, hA.card]
  obtain ⟨a2, a3, h23, eA⟩ := card_eq_two.mp hA'
  have m2 : a2 ∈ A.erase a := by rw [eA]; simp
  have m3 : a3 ∈ A.erase a := by rw [eA]; simp
  replace ⟨n2, m2⟩ := mem_erase.mp m2
  replace ⟨n3, m3⟩ := mem_erase.mp m3
  rw [← card_neighborFinset_eq_degree] at h2
  obtain ⟨l2, hl2, l3, hl3, hl⟩ := one_lt_card.mp h2
  rw [mem_neighborFinset] at hl2 hl3
  have leaf : ∀ l, H.Adj b l → l ∉ B ∧ ∀ z, H.Adj l z → z = b := by
    intro l hbl
    have h1 : l ∉ B := fun h => hB.indep _ hb _ h hbl
    refine ⟨h1, fun z hz => ?_⟩
    have h3 : z ∈ B := by
      by_contra h
      exact hB.out _ h1 _ h hz
    exact (card_le_one.mp (hB.reg l h1).le) z (mem_filter.mpr ⟨h3, hz⟩) b
      (mem_filter.mpr ⟨hb, hbl.symm⟩)
  set P : Finset (α × β) := {(a, b), (a2, l2), (a3, l3)} with hP
  have memP : ∀ p, p ∈ P ↔ p = (a, b) ∨ p = (a2, l2) ∨ p = (a3, l3) := fun p => by simp [hP]
  have hPP : IsPP G H P := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq
      rcases (memP p).mp hp with rfl | rfl | rfl <;> rcases (memP q).mp hq with rfl | rfl | rfl <;>
        simp [n2, n3, h23, n2.symm, n3.symm, h23.symm]
    · intro p hp q hq
      rcases (memP p).mp hp with rfl | rfl | rfl <;> rcases (memP q).mp hq with rfl | rfl | rfl <;>
        simp [hl2.ne, hl3.ne, hl, hl2.ne', hl3.ne', hl.symm]
    · intro p hp q hq e
      refine absurd e (hA.indep _ ?_ _ ?_)
      · rcases (memP p).mp hp with rfl | rfl | rfl <;> assumption
      · rcases (memP q).mp hq with rfl | rfl | rfl <;> assumption
  have cP : P.card = 3 := by
    rw [hP, card_insert_of_notMem, card_pair]
    · simp [h23]
    · simp [n2.symm, n3.symm]
  have frR : ∀ y, y ∈ freeR P ↔ y ≠ b ∧ y ≠ l2 ∧ y ≠ l3 := fun y => by
    rw [mem_freeR]
    constructor
    · intro h
      exact ⟨(h (a, b) (by simp [hP])).symm, (h (a2, l2) (by simp [hP])).symm,
        (h (a3, l3) (by simp [hP])).symm⟩
    · rintro ⟨h1, h2, h3⟩ p hp
      rcases (memP p).mp hp with rfl | rfl | rfl
      exacts [h1.symm, h2.symm, h3.symm]
  have frL : ∀ x, x ∉ A → x ∈ freeL P := fun x hx => mem_freeL.mpr fun p hp e => by
    rcases (memP p).mp hp with rfl | rfl | rfl
    · exact hx (e ▸ ha)
    · exact hx (e ▸ m2)
    · exact hx (e ▸ m3)
  set S := ((H.neighborFinset b).erase l2).erase l3 with hS
  set T := (freeL P) \ G.neighborFinset a with hT
  have hN : G.neighborFinset a ⊆ freeL P := fun x hx =>
    frL x fun h => hA.indep _ ha _ h ((mem_neighborFinset _ _ _).mp hx)
  have cS : S.card + 2 = H.degree b := by
    rw [hS, card_erase_of_mem, card_erase_of_mem, card_neighborFinset_eq_degree]
    · rw [card_neighborFinset_eq_degree] at h2; omega
    · simpa using hl2
    · simpa using ⟨hl.symm, hl3⟩
  have cT : T.card + G.degree a = (freeL P).card := by
    rw [hT, ← card_neighborFinset_eq_degree]
    exact card_sdiff_add_card_eq_card hN
  have cF := hPP.card_freeL
  obtain ⟨g, g1, g2⟩ := exists_equiv hPP.flip hc.symm (A := S) (B := T)
    (fun y hy => by
      rw [freeL_flip, frR]
      simp only [hS, mem_erase, mem_neighborFinset] at hy
      exact ⟨hy.2.2.ne', hy.2.1, hy.1⟩)
    (by rw [freeR_flip]; exact sdiff_subset) (by omega)
  have e1 : g b = a := g1 (b, a) (by simp [hP])
  have e2 : g l2 = a2 := g1 (l2, a2) (by simp [hP])
  have e3 : g l3 = a3 := g1 (l3, a3) (by simp [hP])
  have key : ∀ x ∈ A, ∀ y, G.Adj x y → ¬ H.Adj (g.symm x) (g.symm y) := by
    intro x hx y hxy hadj
    have hy : y ∉ A := fun h => hA.indep _ hx _ h hxy
    have hyb : g.symm y ≠ b := fun e => hy (by
      rw [Equiv.symm_apply_eq, e1] at e; exact e ▸ ha)
    by_cases hxa : x = a
    · subst hxa
      have ex : g.symm x = b := by rw [Equiv.symm_apply_eq, e1]
      rw [ex] at hadj
      have : g.symm y ∈ S := by
        simp only [hS, mem_erase, mem_neighborFinset]
        refine ⟨fun e => hy ?_, fun e => hy ?_, hadj⟩
        · rw [Equiv.symm_apply_eq, e3] at e; rwa [e]
        · rw [Equiv.symm_apply_eq, e2] at e; rwa [e]
      have := g2 _ this
      rw [Equiv.apply_symm_apply] at this
      exact (mem_sdiff.mp this).2 ((mem_neighborFinset _ _ _).mpr hxy)
    · have : x ∈ A.erase a := mem_erase.mpr ⟨hxa, hx⟩
      rw [eA, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · have ex : g.symm x = l2 := by rw [Equiv.symm_apply_eq, e2]
        rw [ex] at hadj
        exact hyb ((leaf l2 hl2).2 _ hadj)
      · have ex : g.symm x = l3 := by rw [Equiv.symm_apply_eq, e3]
        rw [ex] at hadj
        exact hyb ((leaf l3 hl3).2 _ hadj)
  refine ⟨g.symm, fun x y hxy hadj => ?_⟩
  by_cases hx : x ∈ A
  · exact key x hx y hxy hadj
  · by_cases hy : y ∈ A
    · exact key y hy x hxy.symm hadj.symm
    · exact hA.out _ hx _ hy hxy

/-- `x` is adjacent to all centers except `a` and to nothing else. -/
def CleanG (G : SimpleGraph α) (A : Finset α) (a x : α) : Prop :=
  x ∉ A ∧ ∀ z, G.Adj x z ↔ z ∈ A ∧ z ≠ a

/-- `y` is adjacent to the center `b` and to nothing else. -/
def CleanH (H : SimpleGraph β) (B : Finset β) (b y : β) : Prop :=
  y ∉ B ∧ ∀ z, H.Adj y z ↔ z = b

/-- Vertices outside `C` with a neighbour outside `C`. -/
def busy (G : SimpleGraph α) (C : Finset α) : Finset α :=
  univ.filter fun x => x ∉ C ∧ ∃ y ∉ C, G.Adj x y

lemma mem_busy {C : Finset α} {x : α} : x ∈ busy G C ↔ x ∉ C ∧ ∃ y ∉ C, G.Adj x y := by
  simp [busy]

section

variable {A : Finset α} {B : Finset β} {a1 a2 a3 : α} {b1 b2 : β} {m s : ℕ}

lemma pack_zero (hc : Fintype.card α = Fintype.card β) (hA : A = {a1, a2, a3})
    (hB : B = {b1, b2}) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) (hb : b1 ≠ b2)
    (hm : s + 4 ≤ m) (cA : ∀ a ∈ A, m ≤ (univ.filter (CleanG G A a)).card)
    (cB : ∀ b ∈ B, m ≤ (univ.filter (CleanH H B b)).card) (sB : (busy H B).card ≤ s)
    {w : β} (hw : w ∉ B) (hw' : ∀ b ∈ B, ¬ H.Adj w b) : Packs G H := by
  have ma1 : a1 ∈ A := by simp [hA]
  have ma2 : a2 ∈ A := by simp [hA]
  have ma3 : a3 ∈ A := by simp [hA]
  have mb1 : b1 ∈ B := by simp [hB]
  have mb2 : b2 ∈ B := by simp [hB]
  obtain ⟨u1, hu1⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (cA a1 ma1))
  obtain ⟨u2, hu2⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (cA a2 ma2))
  obtain ⟨l1, hl1⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (cB b1 mb1))
  obtain ⟨l2, hl2⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (cB b2 mb2))
  obtain ⟨u1A, U1⟩ := (mem_filter.mp hu1).2
  obtain ⟨u2A, U2⟩ := (mem_filter.mp hu2).2
  obtain ⟨l1B, L1⟩ := (mem_filter.mp hl1).2
  obtain ⟨l2B, L2⟩ := (mem_filter.mp hl2).2
  have U1' : ∀ z, G.Adj z u1 ↔ z ∈ A ∧ z ≠ a1 := fun z => by rw [G.adj_comm]; exact U1 z
  have U2' : ∀ z, G.Adj z u2 ↔ z ∈ A ∧ z ≠ a2 := fun z => by rw [G.adj_comm]; exact U2 z
  have L1' : ∀ z, H.Adj z l1 ↔ z = b1 := fun z => by rw [H.adj_comm]; exact L1 z
  have L2' : ∀ z, H.Adj z l2 ↔ z = b2 := fun z => by rw [H.adj_comm]; exact L2 z
  have ne : ∀ {x y : α}, x ∈ A → y ∉ A → x ≠ y := fun h h' e => h' (e ▸ h)
  have neB : ∀ {x y : β}, x ∈ B → y ∉ B → x ≠ y := fun h h' e => h' (e ▸ h)
  have u12 : u1 ≠ u2 := fun e => ((U2 a2).mp (e ▸ (U1 a2).mpr ⟨ma2, h12.symm⟩)).2 rfl
  have l12 : l1 ≠ l2 := fun e => hb ((L2 b1).mp (e ▸ (L1 b1).mpr rfl))
  have w1 : w ≠ l1 := fun e => hw' b1 mb1 (e ▸ (L1 b1).mpr rfl)
  have w2 : w ≠ l2 := fun e => hw' b2 mb2 (e ▸ (L2 b2).mpr rfl)
  have wb1 : ¬ H.Adj b1 w := fun h => hw' b1 mb1 h.symm
  have wb2 : ¬ H.Adj b2 w := fun h => hw' b2 mb2 h.symm
  have p1 : IsPP G H {(u2, b2)} := ⟨by simp, by simp, by simp⟩
  have p2 : IsPP G H {(u1, b1), (u2, b2)} := by
    refine p1.insert ?_ ?_ ?_
    · simp [mem_freeL, u12.symm]
    · simp [mem_freeR, hb.symm]
    · simp [U1', u2A]
  have p3 : IsPP G H {(a2, l2), (u1, b1), (u2, b2)} := by
    refine p2.insert ?_ ?_ ?_
    · simp [mem_freeL, (ne ma2 u1A).symm, (ne ma2 u2A).symm]
    · simp [mem_freeR, neB mb1 l2B, neB mb2 l2B]
    · simp [U1, U2, L2', hb]
  have p4 : IsPP G H {(a1, l1), (a2, l2), (u1, b1), (u2, b2)} := by
    refine p3.insert ?_ ?_ ?_
    · simp [mem_freeL, (ne ma1 u1A).symm, (ne ma1 u2A).symm, h12.symm]
    · simp [mem_freeR, neB mb1 l1B, neB mb2 l1B, l12.symm]
    · simp [U1, U2, L1', hb.symm, (neB mb1 l2B).symm]
  have p5 : IsPP G H {(a3, w), (a1, l1), (a2, l2), (u1, b1), (u2, b2)} := by
    refine p4.insert ?_ ?_ ?_
    · simp [mem_freeL, (ne ma3 u1A).symm, (ne ma3 u2A).symm, h13, h23]
    · simp [mem_freeR, neB mb1 hw, neB mb2 hw, w1.symm, w2.symm]
    · simp [L1, L2, wb1, wb2, (neB mb1 hw).symm, (neB mb2 hw).symm]
  set P : Finset (α × β) := {(a3, w), (a1, l1), (a2, l2), (u1, b1), (u2, b2)} with hP
  have fA : ∀ x ∈ freeL P, x ∉ A := by
    intro x hx h
    simp [mem_freeL, hP] at hx
    rw [hA] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h
    exacts [hx.2.1 h.symm, hx.2.2.1 h.symm, hx.1 h.symm]
  have fB : ∀ y ∈ freeR P, y ∉ B := by
    intro x hx h
    simp [mem_freeR, hP] at hx
    rw [hB] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with h | h
    exacts [hx.2.2.2.1 h.symm, hx.2.2.2.2 h.symm]
  refine finish_one p5 hc (Cl := univ.filter (CleanG G A a3)) (R := freeR P ∩ busy H B) ?_
    inter_subset_left ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
    have e1 : u1 ≠ x := fun e => ((h2 a3).mp (e ▸ (U1 a3).mpr ⟨ma3, h13.symm⟩)).2 rfl
    have e2 : u2 ≠ x := fun e => ((h2 a3).mp (e ▸ (U2 a3).mpr ⟨ma3, h23.symm⟩)).2 rfl
    simp [mem_freeL, hP, ne ma1 h1, ne ma2 h1, ne ma3 h1, e1, e2]
  · have := card_le_card (inter_subset_right : freeR P ∩ busy H B ⊆ busy H B)
    have := cA a3 ma3
    omega
  · intro x hx y hy hxy
    exact fA y hy (((mem_filter.mp hx).2.2 y).mp hxy).1
  · intro x hx y hy hxy
    exact mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, fB x hx, y, fB y hy, hxy⟩⟩
  · intro p hp x hx y hy h1 h2
    simp only [hP, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨mem_inter.mpr ⟨hy, mem_filter.mpr ⟨mem_univ _, fB y hy, w, hw, h2.symm⟩⟩,
        fun h => (((mem_filter.mp h).2.2 a3).mp h1.symm).2 rfl⟩
    · exact absurd mb1 (((L1 y).mp h2) ▸ fB y hy)
    · exact absurd mb2 (((L2 y).mp h2) ▸ fB y hy)
    · exact absurd ((U1 x).mp h1).1 (fA x hx)
    · exact absurd ((U2 x).mp h1).1 (fA x hx)

lemma pack_one (hc : Fintype.card α = Fintype.card β) (hA : A = {a1, a2, a3})
    (hB : B = {b1, b2}) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) (hb : b1 ≠ b2)
    (hm : s + 4 ≤ m) (cA : ∀ a ∈ A, m ≤ (univ.filter (CleanG G A a)).card)
    (cB : ∀ b ∈ B, m ≤ (univ.filter (CleanH H B b)).card) (sA : (busy G A).card ≤ s)
    {u : α} (hu : u ∉ A) (hu1 : ¬ G.Adj u a1) (hu2 : ¬ G.Adj u a2) : Packs G H := by
  have ma1 : a1 ∈ A := by simp [hA]
  have ma2 : a2 ∈ A := by simp [hA]
  have ma3 : a3 ∈ A := by simp [hA]
  have mb1 : b1 ∈ B := by simp [hB]
  have mb2 : b2 ∈ B := by simp [hB]
  obtain ⟨v, hv⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (cA a3 ma3))
  obtain ⟨l1, hl1, l2, hl2, l12⟩ := one_lt_card.mp (lt_of_lt_of_le (by omega) (cB b1 mb1))
  obtain ⟨l3, hl3⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (cB b2 mb2))
  obtain ⟨vA, V⟩ := (mem_filter.mp hv).2
  obtain ⟨l1B, L1⟩ := (mem_filter.mp hl1).2
  obtain ⟨l2B, L2⟩ := (mem_filter.mp hl2).2
  obtain ⟨l3B, L3⟩ := (mem_filter.mp hl3).2
  have V' : ∀ z, G.Adj z v ↔ z ∈ A ∧ z ≠ a3 := fun z => by rw [G.adj_comm]; exact V z
  have L1' : ∀ z, H.Adj z l1 ↔ z = b1 := fun z => by rw [H.adj_comm]; exact L1 z
  have L2' : ∀ z, H.Adj z l2 ↔ z = b1 := fun z => by rw [H.adj_comm]; exact L2 z
  have L3' : ∀ z, H.Adj z l3 ↔ z = b2 := fun z => by rw [H.adj_comm]; exact L3 z
  have ne : ∀ {x y : α}, x ∈ A → y ∉ A → x ≠ y := fun h h' e => h' (e ▸ h)
  have neB : ∀ {x y : β}, x ∈ B → y ∉ B → x ≠ y := fun h h' e => h' (e ▸ h)
  have uv : u ≠ v := fun e => hu1 (e ▸ (V a1).mpr ⟨ma1, h13⟩)
  have l13 : l1 ≠ l3 := fun e => hb ((L3 b1).mp (e ▸ (L1 b1).mpr rfl))
  have l23 : l2 ≠ l3 := fun e => hb ((L3 b1).mp (e ▸ (L2 b1).mpr rfl))
  have p1 : IsPP H G {(b2, v)} := ⟨by simp, by simp, by simp⟩
  have p2 : IsPP H G {(b1, u), (b2, v)} := by
    refine p1.insert ?_ ?_ ?_
    · simp [mem_freeL, hb.symm]
    · simp [mem_freeR, uv.symm]
    · simp [V, hu]
  have p3 : IsPP H G {(l3, a3), (b1, u), (b2, v)} := by
    refine p2.insert ?_ ?_ ?_
    · simp [mem_freeL, neB mb1 l3B, neB mb2 l3B]
    · simp [mem_freeR, (ne ma3 hu).symm, (ne ma3 vA).symm]
    · simp [L3', V, hb]
  have p4 : IsPP H G {(l2, a2), (l3, a3), (b1, u), (b2, v)} := by
    refine p3.insert ?_ ?_ ?_
    · simp [mem_freeL, neB mb1 l2B, neB mb2 l2B, l23.symm]
    · simp [mem_freeR, (ne ma2 hu).symm, (ne ma2 vA).symm, h23.symm]
    · simp [L2', hb.symm, hu2, (neB mb1 l3B).symm]
  have p5 : IsPP H G {(l1, a1), (l2, a2), (l3, a3), (b1, u), (b2, v)} := by
    refine p4.insert ?_ ?_ ?_
    · simp [mem_freeL, neB mb1 l1B, neB mb2 l1B, l12.symm, l13.symm]
    · simp [mem_freeR, (ne ma1 hu).symm, (ne ma1 vA).symm, h12.symm, h13.symm]
    · simp [L1', hb.symm, hu1, (neB mb1 l3B).symm, (neB mb1 l2B).symm]
  set P : Finset (β × α) := {(l1, a1), (l2, a2), (l3, a3), (b1, u), (b2, v)} with hP
  have fA : ∀ x ∈ freeR P, x ∉ A := by
    intro x hx h
    simp [mem_freeR, hP] at hx
    rw [hA] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h
    exacts [hx.1 h.symm, hx.2.1 h.symm, hx.2.2.1 h.symm]
  have fB : ∀ y ∈ freeL P, y ∉ B := by
    intro x hx h
    simp [mem_freeL, hP] at hx
    rw [hB] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with h | h
    exacts [hx.2.2.2.1 h.symm, hx.2.2.2.2 h.symm]
  refine (finish_one p5 hc.symm (Cl := (univ.filter (CleanH H B b2)).erase l3)
    (R := freeR P ∩ busy G A) ?_ inter_subset_left ?_ ?_ ?_ ?_).symm
  · intro x hx
    obtain ⟨h0, hx⟩ := mem_erase.mp hx
    obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
    have e1 : l1 ≠ x := fun e => hb ((h2 b1).mp (e ▸ (L1 b1).mpr rfl))
    have e2 : l2 ≠ x := fun e => hb ((h2 b1).mp (e ▸ (L2 b1).mpr rfl))
    simp [mem_freeL, hP, neB mb1 h1, neB mb2 h1, h0.symm, e1, e2]
  · have := card_le_card (inter_subset_right : freeR P ∩ busy G A ⊆ busy G A)
    have := cB b2 mb2
    rw [card_erase_of_mem hl3]
    omega
  · intro x hx y hy hxy
    have := ((mem_filter.mp (mem_erase.mp hx).2).2.2 y).mp hxy
    exact fB y hy (this ▸ mb2)
  · intro x hx y hy hxy
    exact mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, fA x hx, y, fA y hy, hxy⟩⟩
  · intro p hp x hx y hy h1 h2
    simp only [hP, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact absurd mb1 (((L1 x).mp h1) ▸ fB x hx)
    · exact absurd mb1 (((L2 x).mp h1) ▸ fB x hx)
    · exact absurd mb2 (((L3 x).mp h1) ▸ fB x hx)
    · exact ⟨mem_inter.mpr ⟨hy, mem_filter.mpr ⟨mem_univ _, fA y hy, u, hu, h2.symm⟩⟩,
        fun h => hb (((mem_filter.mp (mem_erase.mp h).2).2.2 b1).mp h1.symm)⟩
    · exact absurd ((V y).mp h2).1 (fA y hy)

/-- A pair close to the extremal structure, with at most `3n - 8` edges, packs or has exactly
that structure. -/
lemma size_end (hc : Fintype.card α = Fintype.card β) (hA : A.card = 3) (hB : B.card = 2)
    (hm : s + 4 ≤ m) (cA : ∀ a ∈ A, m ≤ (univ.filter (CleanG G A a)).card)
    (cB : ∀ b ∈ B, m ≤ (univ.filter (CleanH H B b)).card) (sA : (busy G A).card ≤ s)
    (sB : (busy H B).card ≤ s)
    (he : G.edgeFinset.card + H.edgeFinset.card + 8 ≤ 3 * Fintype.card α)
    (hno : ¬ Packs G H) : SizeExc G H := by
  obtain ⟨b1, b2, hb, eB⟩ := card_eq_two.mp hB
  have h1 : ∀ x ∉ B, 1 ≤ (B.filter fun a => H.Adj x a).card := by
    intro w hw
    by_contra h
    obtain ⟨a1, a2, a3, h12, h13, h23, eA⟩ := card_eq_three.mp hA
    refine hno (pack_zero hc eA eB h12 h13 h23 hb hm cA cB sB hw fun b hb hwb => h ?_)
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hwb⟩⟩
  have h2 : ∀ x ∉ A, 2 ≤ (A.filter fun a => G.Adj x a).card := by
    intro u hu
    by_contra h
    have h3 := card_filter_add_card_filter_not (s := A) (fun a => G.Adj u a)
    obtain ⟨a1, h4, a2, h5, h12⟩ := one_lt_card.mp
      (by omega : 1 < (A.filter fun a => ¬ G.Adj u a).card)
    obtain ⟨m1, n1⟩ := mem_filter.mp h4
    obtain ⟨m2, n2⟩ := mem_filter.mp h5
    have h6 : ((A.erase a1).erase a2).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, m2⟩), card_erase_of_mem m1, hA]
    obtain ⟨a3, h7⟩ := card_eq_one.mp h6
    have m3 : a3 ∈ (A.erase a1).erase a2 := by rw [h7]; simp
    simp only [mem_erase] at m3
    have eA : A = {a1, a2, a3} := by
      rw [← h7, insert_erase (mem_erase.mpr ⟨h12.symm, m2⟩), insert_erase m1]
    exact hno (pack_one hc eA eB h12 m3.2.1.symm m3.1.symm hb hm cA cB sA hu n1 n2)
  have g1 := cross_ge h1
  have g2 := cross_ge h2
  have g3 := two_mul_edges G A
  have g4 := two_mul_edges H B
  rw [hB] at g1
  rw [hA] at g2
  have hubG : IsHub G A 3 2 := isHub_of_edges hA h2 (by omega)
  have hubH : IsHub H B 2 1 := isHub_of_edges hB h1 (by omega)
  refine ⟨A, B, hubG, hubH, fun a ha b hb => ?_⟩
  by_contra h
  refine hno (packs_of_hub hc hubG hubH ha hb (by omega) ?_)
  have h3 : univ.filter (CleanH H B b) ⊆ H.neighborFinset b := fun y hy =>
    (mem_neighborFinset _ _ _).mpr (((mem_filter.mp hy).2.2 b).mpr rfl).symm
  have := card_le_card h3
  rw [card_neighborFinset_eq_degree] at this
  have := cB b hb
  omega

end

end

end ZakGraphPacking
