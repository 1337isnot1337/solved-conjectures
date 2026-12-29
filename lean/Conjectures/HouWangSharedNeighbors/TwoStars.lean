import Conjectures.HouWangSharedNeighbors.Offsite
import Conjectures.HouWangSharedNeighbors.CountingLemma

/-!
# Two disjoint stars of rich pairs

Two disjoint stars with `2l` rich pairs each and good centres extend to a copy of the expanded
tree, if some point of `W` has enough usable pairs in `W`. A graph close to two disjoint complete
graphs has such stars.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r L l : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}
  {W : Finset (Fin n)}

/-- A graph with nearly all edges inside two parts of size `2l + 1` has vertices of full degree in
each part, more than the number `z` of vertices to be avoided. -/
lemma full_vertex {H : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)} (hS : Disjoint S₁ S₂)
    (h1 : S₁.card = 2 * l + 1) (h2 : S₂.card = 2 * l + 1)
    (hE : ∀ x y, H.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)) {z : ℕ}
    (he : 2 * l * (2 * l) + l + z ≤ (prs H).card) (Z : Finset (Fin n)) (hZ : Z.card ≤ z) :
    ∃ x ∈ S₁, x ∉ Z ∧ (nb H x).card = 2 * l ∧ insert x (nb H x) ⊆ S₁ := by
  have hsub1 : ∀ x ∈ S₁, nb H x ⊆ S₁.erase x := fun x hx y hy =>
    mem_erase.mpr ⟨(mem_nb.mp hy).ne', ((hE x y (mem_nb.mp hy)).resolve_right fun h =>
      disjoint_left.mp hS hx h.1).2⟩
  have hsub2 : ∀ x ∈ S₂, nb H x ⊆ S₂.erase x := fun x hx y hy =>
    mem_erase.mpr ⟨(mem_nb.mp hy).ne', ((hE x y (mem_nb.mp hy)).resolve_left fun h =>
      disjoint_left.mp hS h.1 hx).2⟩
  have d1 : ∀ x ∈ S₁, (nb H x).card ≤ 2 * l := fun x hx => by
    have := card_le_card (hsub1 x hx); rw [card_erase_of_mem hx, h1] at this; omega
  have d2 : ∀ x ∈ S₂, (nb H x).card ≤ 2 * l := fun x hx => by
    have := card_le_card (hsub2 x hx); rw [card_erase_of_mem hx, h2] at this; omega
  have hsum : ∑ x ∈ S₁, (nb H x).card + ∑ x ∈ S₂, (nb H x).card = 2 * (prs H).card := by
    rw [← handshake, ← sum_union hS]
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro y hy
    rw [mem_union, not_or] at hx
    exact (hE x y (mem_nb.mp hy)).elim (fun h => hx.1 h.1) fun h => hx.2 h.1
  have s2 := sum_le_card_nsmul S₂ _ _ d2
  rw [h2, smul_eq_mul] at s2
  by_contra hcon; push Not at hcon
  -- outside `Z` every degree in `S₁` is smaller than `2l`
  have hlt : ∀ x ∈ S₁ \ Z, (nb H x).card + 1 ≤ 2 * l := fun x hx => by
    obtain ⟨hx, hxZ⟩ := mem_sdiff.mp hx
    refine Nat.lt_of_le_of_ne (d1 x hx) fun h => hcon x hx hxZ h ?_
    exact insert_subset hx ((hsub1 x hx).trans (erase_subset _ _))
  have s1 := sum_le_sum hlt
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at s1
  have s3 : ∑ x ∈ S₁, (nb H x).card =
      ∑ x ∈ S₁ \ Z, (nb H x).card + ∑ x ∈ S₁ ∩ Z, (nb H x).card := by
    rw [← sum_union (disjoint_sdiff_inter S₁ Z), sdiff_union_inter]
  have s4 := sum_le_card_nsmul (S₁ ∩ Z) _ _ fun x hx => d1 x (mem_inter.mp hx).1
  rw [smul_eq_mul] at s4
  have c1 := card_sdiff_add_card_inter S₁ Z
  have c2 : (S₁ ∩ Z).card ≤ z := (card_le_card inter_subset_right).trans hZ
  rw [h1] at c1
  have e1 : (S₁ \ Z).card * (2 * l) + (S₁ ∩ Z).card * (2 * l) = (2 * l + 1) * (2 * l) := by
    rw [← add_mul, c1]
  have e2 : (2 * l + 1) * (2 * l) = 2 * l * (2 * l) + 2 * l := by ring
  rw [e2] at s2 e1
  omega

/-- Rich pairs of the members off `W` with good points avoid `W`, and members extend them. -/
lemma isStar_of_offGood {j : ℕ} {c : Fin n} {E : Fin j → Finset (Fin n)}
    (hE : ∀ i, E i ∈ offGood F L W ∧ c ∈ E i) (hi : ∀ i i', i ≠ i' → E i ∩ E i' = {c}) :
    IsStar F L W c E := by
  refine ⟨fun i => ⟨(mem_filter.mp (hE i).1).1, (hE i).2, (mem_filter.mp (hE i).1).2.1⟩, hi,
    fun i => ?_⟩
  obtain ⟨p, hp, hpc⟩ := exists_mem_ne
    (by have := (mem_filter.mp (hE i).1).2.2; omega : 1 < (E i ∩ goods F L W).card) c
  obtain ⟨h1, h2⟩ := mem_inter.mp hp
  exact ⟨p, h1, hpc, (mem_filter.mp h2).2⟩

/-- Data on the tree needed for the second embedding. -/
structure TreeData (T : SimpleGraph (Fin m)) (A : Finset (Fin m)) (l b : ℕ) : Prop where
  acyc : T.IsAcyclic
  bip : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)
  min : ∃ x ∈ A, (nb T x).card = 2 * l + 1
  shared : ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ y, x₁ ≠ x₂ ∧ T.Adj x₁ y ∧ T.Adj x₂ y ∧
    (nb T x₁).card = 2 * l + 1 ∧ (nb T x₂).card = 2 * l + 1 ∧ (nb T y).card = b + 2

/-- No linear star with `2l + 1` petals off `W`. -/
lemma no_star {b : ℕ} (hr : ∀ E ∈ F, E.card = r) (hT : TreeData T A l b)
    (hW : W.card + 1 = A.card) (hL : m + 2 * (m * m * r) ≤ L)
    (hG : m + ((2 * l + 1) * r + 1) ≤ (goods F L W).card) (hF : Free T r F) :
    ¬ HasLinStar (offGood F L W) (2 * l + 1) := by
  rintro ⟨c, E, h1, h2⟩
  obtain ⟨a₀, ha, hk⟩ := hT.min
  refine star_embeds hr hT.bip hW hL ha hk (isStar_of_offGood h1 h2) ?_ hG hF
  exact disjoint_left.mp (mem_filter.mp (h1 0).1).2.1 (h1 0).2

/-- **Two disjoint graph stars extend to the tree.** -/
lemma no_two_stars {b : ℕ} (hl : 1 ≤ l) (hr : ∀ E ∈ F, E.card = r) (hT : TreeData T A l b)
    (hW : W.card + 1 = A.card) (hL : m + 2 * (m * m * r) + r + (4 * l) * (r + 3) + 4 * l + 2 ≤ L)
    (hG : m + (2 * (2 * l * r) + r) ≤ (goods F L W).card) (hF : Free T r F)
    {w₀ w' : Fin n} (hw₀ : w₀ ∈ W) (Nw F₀ : Finset (Fin n)) (hNw : Nw ⊆ W.erase w₀)
    (hNc : b ≤ Nw.card) (hNr : ∀ w ∈ Nw, w ≠ w' → Rich F L {w₀, w})
    (hF₀r : F₀.card ≤ r) (hF₀ : w' ∈ Nw → F₀ ∈ F ∧ F₀ ∩ W = {w₀, w'})
    {H : SimpleGraph (Fin n)} (hH : ∀ x y, H.Adj x y → (richG (offGood F L W) L).Adj x y)
    {x y : Fin n} (hx : (nb H x).card = 2 * l) (hy : (nb H y).card = 2 * l)
    (hxy : Disjoint (insert x (nb H x)) (insert y (nb H y)))
    (hxF : Disjoint (insert x (nb H x)) F₀) (hyF : Disjoint (insert y (nb H y)) F₀)
    (hxg : Good F L W x) (hyg : Good F L W y) : False := by
  have hrA : ∀ E ∈ offGood F L W, E.card ≤ r := fun E hE => (hr E (mem_filter.mp hE).1).le
  let e₁ := equivFinOfCardEq hx
  let e₂ := equivFinOfCardEq hy
  let p : Fin (2 * l) ⊕ Fin (2 * l) → Fin n := Sum.elim (fun i => e₁.symm i) (fun i => e₂.symm i)
  let c : Fin (2 * l) ⊕ Fin (2 * l) → Fin n := Sum.elim (fun _ => x) (fun _ => y)
  set X := insert x (nb H x) ∪ insert y (nb H y) ∪ F₀ with hX
  have hXc : X.card ≤ 4 * l + 2 + r := by
    have a1 := card_union_le (insert x (nb H x) ∪ insert y (nb H y)) F₀
    have a2 := card_union_le (insert x (nb H x)) (insert y (nb H y))
    have a3 := card_insert_le x (nb H x)
    have a4 := card_insert_le y (nb H y)
    rw [hX]; omega
  have had : ∀ i, H.Adj (c i) (p i) := by
    rintro (i | i)
    exacts [mem_nb.mp (e₁.symm i).2, mem_nb.mp (e₂.symm i).2]
  obtain ⟨E, h1, h3⟩ := exists_extensions hrA (fun i => {c i, p i}) X univ
    (fun i _ => (hH _ _ (had i)).2) (by
      rw [card_univ, Fintype.card_sum, Fintype.card_fin]
      have : (2 * l + 2 * l) * r ≤ 4 * l * (r + 3) := by nlinarith
      omega)
  have hp₁ : ∀ i, p (Sum.inl i) ∈ insert x (nb H x) := fun i => mem_insert_of_mem (e₁.symm i).2
  have hp₂ : ∀ i, p (Sum.inr i) ∈ insert y (nb H y) := fun i => mem_insert_of_mem (e₂.symm i).2
  have hpart : ∀ i z, z ∈ E i → z = c i ∨ z = p i ∨ (z ∉ X ∧ z ∈ E i \ {c i, p i}) := by
    intro i z hz
    by_cases h : z ∈ ({c i, p i} : Finset (Fin n))
    · simp only [mem_insert, mem_singleton] at h; tauto
    · have h4 := mem_sdiff.mpr ⟨hz, h⟩
      exact Or.inr (Or.inr ⟨disjoint_left.mp (h1 i (mem_univ _)).2.2 h4, h4⟩)
  have hcX : ∀ i, c i ∈ X ∧ p i ∈ X := by
    rintro (i | i)
    · exact ⟨mem_union_left _ (mem_union_left _ (mem_insert_self _ _)),
        mem_union_left _ (mem_union_left _ (hp₁ i))⟩
    · exact ⟨mem_union_left _ (mem_union_right _ (mem_insert_self _ _)),
        mem_union_left _ (mem_union_right _ (hp₂ i))⟩
  have hmeet : ∀ i i', i ≠ i' → ∀ z ∈ E i, z ∈ E i' → (z = c i ∨ z = p i) ∧ (z = c i' ∨ z = p i') := by
    intro i i' hne z hz hz'
    have cc : ∀ j, z = c j ∨ z = p j → z ∈ X := fun j h => by
      rcases h with rfl | rfl
      exacts [(hcX j).1, (hcX j).2]
    rcases hpart i z hz with h | h | ⟨h, h4⟩ <;> rcases hpart i' z hz' with h' | h' | ⟨h', h5⟩
    · tauto
    · tauto
    · exact absurd (cc i (Or.inl h)) h'
    · tauto
    · tauto
    · exact absurd (cc i (Or.inr h)) h'
    · exact absurd (cc i' (Or.inl h')) h
    · exact absurd (cc i' (Or.inr h')) h
    · exact absurd h5 (disjoint_left.mp (h3 i (mem_univ _) i' (mem_univ _) hne) h4)
  have hcE : ∀ i, c i ∈ E i := fun i => (h1 i (mem_univ _)).2.1 (by simp)
  have hin : ∀ (i i' : Fin (2 * l) ⊕ Fin (2 * l)), i ≠ i' → c i = c i' → p i ≠ p i' →
      E i ∩ E i' = {c i} := by
    intro i i' hne hc hpp
    ext z; rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hz, hz'⟩
      obtain ⟨a, a'⟩ := hmeet i i' hne z hz hz'
      rcases a with a | a
      · exact a
      · rcases a' with a' | a'
        · exact a'.trans hc.symm
        · exact absurd (a.symm.trans a') hpp
    · rintro rfl; exact ⟨hcE i, hc ▸ hcE i'⟩
  have st₁ : IsStar F L W x fun i => E (Sum.inl i) := isStar_of_offGood
    (fun i => ⟨(h1 _ (mem_univ _)).1, hcE (Sum.inl i)⟩) fun i i' hne =>
      hin (Sum.inl i) (Sum.inl i') (fun h => hne (Sum.inl_injective h)) rfl
        fun h => hne (e₁.symm.injective (Subtype.ext h))
  have st₂ : IsStar F L W y fun i => E (Sum.inr i) := isStar_of_offGood
    (fun i => ⟨(h1 _ (mem_univ _)).1, hcE (Sum.inr i)⟩) fun i i' hne =>
      hin (Sum.inr i) (Sum.inr i') (fun h => hne (Sum.inr_injective h)) rfl
        fun h => hne (e₂.symm.injective (Subtype.ext h))
  obtain ⟨x₁, hx₁, x₂, hx₂, y₀, hne, ha₁, ha₂, hd₁, hd₂, hdy⟩ := hT.shared
  have hcap : ∀ y, T.Adj x₁ y → T.Adj x₂ y → y = y₀ := common_unique hT.acyc hT.bip hx₁ hne ha₁ ha₂
  have hF₀E : ∀ i, Disjoint F₀ (E i) := by
    intro i; rw [disjoint_left]; intro z hz hz'
    rcases hpart i z hz' with h | h | ⟨h, -⟩
    · rcases i with i | i
      · exact disjoint_left.mp hxF (h ▸ mem_insert_self _ _) hz
      · exact disjoint_left.mp hyF (h ▸ mem_insert_self _ _) hz
    · rcases i with i | i
      · exact disjoint_left.mp hxF (h ▸ hp₁ i) hz
      · exact disjoint_left.mp hyF (h ▸ hp₂ i) hz
    · exact h (mem_union_right _ hz)
  refine two_stars_embed hr hT.bip hW (by omega) (by omega) hx₁ hx₂ hne ha₁ ha₂ hd₁ hd₂ hcap st₁ st₂
    (fun i i' => ?_) hxg hyg hw₀ (w' := w') Nw F₀ hNw (by omega) hNr hF₀r (fun hw => ?_) hG hF
  · rw [disjoint_left]; intro z hz hz'
    obtain ⟨a, a'⟩ := hmeet _ _ (by simp) z hz hz'
    have b1 : z ∈ insert x (nb H x) := by
      rcases a with rfl | rfl
      exacts [mem_insert_self _ _, hp₁ i]
    have b2 : z ∈ insert y (nb H y) := by
      rcases a' with rfl | rfl
      exacts [mem_insert_self _ _, hp₂ i']
    exact disjoint_left.mp hxy b1 b2
  · obtain ⟨a1, a2⟩ := hF₀ hw
    exact ⟨a1, a2, fun i => hF₀E _, fun i => hF₀E _⟩

end

end HouWangSharedNeighbors
