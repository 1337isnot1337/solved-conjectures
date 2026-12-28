import Conjectures.IntersectingShadowThreshold.Colex

/-!
# Intersecting shadow thresholds: the binomial representation

`cascade r a` is computed from the binomial representation of `a` and bounds the shadow of `a`
sets of size `r` from below. It replaces the real-variable (Lovász) form of Kruskal–Katona in
Section 7 of the written proof.
-/

namespace IntersectingShadowThreshold

open Finset
open scoped FinsetFamily

/-- Search upwards from `n` for the last index with `C(n, r) ≤ a`, in at most `fuel` steps. -/
def topIndex (r a : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if (n + 1).choose r ≤ a then topIndex r a fuel (n + 1) else n

/-- If `a = C(n, r) + C(n', r - 1) + …` with `n > n' > …`, this is
`C(n, r - 1) + C(n', r - 2) + …`. -/
def cascade : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, a =>
    if a = 0 then 0 else
      (topIndex (r + 1) a a (r + 1)).choose r +
        cascade r (a - (topIndex (r + 1) a a (r + 1)).choose (r + 1))

lemma topIndex_spec {r a : ℕ} : ∀ fuel n, n.choose r ≤ a → a < (n + fuel + 1).choose r →
    n ≤ topIndex r a fuel n ∧ (topIndex r a fuel n).choose r ≤ a ∧
      a < (topIndex r a fuel n + 1).choose r
  | 0, n, h1, h2 => ⟨le_rfl, h1, h2⟩
  | fuel + 1, n, h1, h2 => by
    rw [topIndex]
    split_ifs with h
    · have := topIndex_spec fuel (n + 1) h (by convert h2 using 2; ring)
      exact ⟨by omega, this.2⟩
    · exact ⟨le_rfl, h1, not_le.1 h⟩

lemma colex_lt_of_range {n x : ℕ} {X Y : Finset ℕ} (hY : Y ⊆ range n) (hx : x ∈ X)
    (hn : n ≤ x) : toColex Y < toColex X := by
  have hxY : x ∉ Y := fun h => by have := mem_range.1 (hY h); omega
  refine Colex.toColex_lt_toColex.2 ⟨fun h => hxY (h ▸ hx), fun a ha _ => ⟨x, hx, hxY, ?_⟩⟩
  have := mem_range.1 (hY ha); omega

/-- An initial segment smaller than `C(n, r)` lies in `[n]`. -/
lemma initSeg_small {n r : ℕ} {C : Finset (Finset ℕ)} (h : Colex.IsInitSeg C r)
    (hc : #C < n.choose r) : ∀ X ∈ C, X ⊆ range n := by
  intro X hX
  by_contra hn
  obtain ⟨x, hx, hxn⟩ := not_subset.1 hn
  have : powersetCard r (range n) ⊆ C := fun Y hY => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hY
    exact h.2 hX ⟨colex_lt_of_range h1 hx (by simpa using hxn), h2⟩
  have := card_le_card this
  rw [card_powersetCard, card_range] at this
  omega

/-- All `(r+1)`-sets on `[n]`, followed by a segment of `r`-sets on `[n]` joined with `n`. -/
lemma initSeg_cone {n r : ℕ} {C : Finset (Finset ℕ)} (h : Colex.IsInitSeg C r)
    (hn : ∀ X ∈ C, X ⊆ range n) :
    Colex.IsInitSeg (powersetCard (r + 1) (range n) ∪ C.image (insert n)) (r + 1) := by
  constructor
  · intro X hX
    rcases mem_union.1 hX with hX | hX
    · exact (mem_powersetCard.1 hX).2
    · obtain ⟨S, hS, rfl⟩ := mem_image.1 hX
      rw [card_insert_of_notMem fun h' => by simpa using hn S hS h', h.1 hS]
  · rintro X Y hX ⟨h1, h2⟩
    rw [mem_union]
    rcases mem_union.1 hX with hX | hX
    · exact Or.inl (mem_powersetCard.2 ⟨range_of_colex_lt (mem_powersetCard.1 hX).1 h1, h2⟩)
    · obtain ⟨S, hS, rfl⟩ := mem_image.1 hX
      have hSn := hn S hS
      have hnS : n ∉ S := fun h' => by simpa using hSn h'
      have hY : Y ⊆ range (n + 1) := range_of_colex_lt (by
        rw [range_add_one]; exact insert_subset_insert _ hSn) h1
      by_cases hnY : n ∈ Y
      · right
        refine mem_image.2 ⟨Y.erase n, h.2 hS ⟨?_, ?_⟩, insert_erase hnY⟩
        · have h3 := (Colex.toColex_sdiff_lt_toColex_sdiff (u := {n})
            (singleton_subset_iff.2 hnY) (singleton_subset_iff.2 (mem_insert_self n S))).2 h1
          rwa [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert hnS] at h3
        · rw [card_erase_of_mem hnY, h2]; rfl
      · left
        refine mem_powersetCard.2 ⟨fun y hy => mem_range.2 ?_, h2⟩
        have h3 := mem_range.1 (hY hy)
        have : y ≠ n := fun he => hnY (he ▸ hy)
        omega

lemma exists_cascade : ∀ r a, (1 ≤ r ∨ a ≤ 1) →
    ∃ C : Finset (Finset ℕ), Colex.IsInitSeg C r ∧ #C = a ∧ cascade r a ≤ #(∂ C)
  | 0, a, h => ⟨colexSeg 0 a, (colexSeg_spec h).1, (colexSeg_spec h).2, Nat.zero_le _⟩
  | r + 1, a, _ => by
    by_cases ha : a = 0
    · subst ha; exact ⟨∅, Colex.isInitSeg_empty, rfl, by simp [cascade]⟩
    · rw [cascade, ite_eq_right ha]
      obtain ⟨h1, h2, h3⟩ := topIndex_spec (r := r + 1) (a := a) a (r + 1)
        (by rw [Nat.choose_self]; omega) (by
          have := BellSkandera.le_choose_add (a + 1) (r + 1) (by omega)
          rw [show r + 1 + a + 1 = a + 1 + (r + 1) by ring]; omega)
      set n := topIndex (r + 1) a a (r + 1)
      have h4 : a - n.choose (r + 1) < n.choose r := by
        rw [Nat.choose_succ_succ] at h3
        simp only [Nat.succ_eq_add_one] at h3
        omega
      obtain ⟨C, hC, hc, hs⟩ := exists_cascade r (a - n.choose (r + 1)) (by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · right; simp at h4 ⊢; omega
        · exact Or.inl hr)
      have hn := initSeg_small hC (hc ▸ h4)
      have hnot : ∀ X ∈ C, n ∉ X := fun X hX h' => by simpa using hn X hX h'
      have hinj : ∀ D : Finset (Finset ℕ), (∀ X ∈ D, n ∉ X) → #(D.image (insert n)) = #D := by
        intro D hD
        refine card_image_of_injOn fun X hX Y hY he => ?_
        rw [← erase_insert (hD X hX), he, erase_insert (hD Y hY)]
      have hdis : ∀ (i : ℕ) (D : Finset (Finset ℕ)),
          Disjoint (powersetCard i (range n)) (D.image (insert n)) := by
        intro i D
        refine disjoint_left.2 fun X hX hX' => ?_
        obtain ⟨S, -, rfl⟩ := mem_image.1 hX'
        have := (mem_powersetCard.1 hX).1 (mem_insert_self n S)
        simp at this
      refine ⟨_, initSeg_cone hC hn, ?_, ?_⟩
      · rw [card_union_of_disjoint (hdis _ _), hinj C hnot, hc, card_powersetCard, card_range]
        omega
      · have hsub : powersetCard r (range n) ∪ (∂ C).image (insert n) ⊆
            ∂ (powersetCard (r + 1) (range n) ∪ C.image (insert n)) := by
          intro S hS
          rcases mem_union.1 hS with hS | hS
          · obtain ⟨h5, h6⟩ := mem_powersetCard.1 hS
            obtain ⟨x, hx, hxS⟩ := exists_mem_notMem_of_card_lt_card
              (s := S) (t := range n) (by rw [card_range]; omega)
            refine mem_shadow_iff_insert_mem.2 ⟨x, hxS, mem_union_left _
              (mem_powersetCard.2 ⟨insert_subset hx h5, ?_⟩)⟩
            rw [card_insert_of_notMem hxS, h6]
          · obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hS
            obtain ⟨x, hx, hxZ⟩ := mem_shadow_iff_insert_mem.1 hZ
            have hxn : x ≠ n := fun he => hnot _ hxZ (he ▸ mem_insert_self x Z)
            refine mem_shadow_iff_insert_mem.2 ⟨x, ?_, mem_union_right _
              (mem_image.2 ⟨insert x Z, hxZ, insert_comm _ _ _⟩)⟩
            simp [hxn, hx]
        have h5 := card_le_card hsub
        have hnot' : ∀ X ∈ ∂ C, n ∉ X := by
          intro X hX hX'
          obtain ⟨Z, hZ, hXZ⟩ := exists_subset_of_mem_shadow hX
          exact hnot Z hZ (hXZ hX')
        rw [card_union_of_disjoint (hdis _ _), hinj _ hnot', card_powersetCard, card_range] at h5
        omega

/-- **Kruskal–Katona, numerical form**: at least `a` sets of size `r ≥ 1` have at least
`cascade r a` sets in their shadow. -/
theorem cascade_le {r a : ℕ} (hr : 1 ≤ r) {𝒜 : Finset (Finset ℕ)}
    (h : (𝒜 : Set (Finset ℕ)).Sized r) (ha : a ≤ #𝒜) : cascade r a ≤ #(∂ 𝒜) := by
  obtain ⟨ℬ, hℬ, hc⟩ := exists_subset_card_eq ha
  have h1 := colexShadow_le (v := r - 1) (h.mono (coe_subset.2 hℬ))
  obtain ⟨C, hC, hCc, hCs⟩ := exists_cascade r a (Or.inl hr)
  obtain ⟨h2, h3⟩ := colexSeg_spec (u := r) (a := a) (Or.inl hr)
  have he : C = colexSeg r a := by
    rcases hC.total h2 with h4 | h4
    · exact eq_of_subset_of_card_le h4 (by omega)
    · exact (eq_of_subset_of_card_le h4 (by omega)).symm
  rw [colexShadow, hc, ← he, show r - (r - 1) = 1 by omega] at h1
  exact hCs.trans (h1.trans (card_le_card (shadow_mono hℬ)))

end IntersectingShadowThreshold
