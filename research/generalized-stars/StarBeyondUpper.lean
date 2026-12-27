import StarBeyondDefs

/-!
# A sharp obstruction from one additional clique

Add a vertex to a complete k-set and complete a single r-clique through
the new vertex. Each old vertex of that clique gains exactly as many
edges as there are ways to choose j-1 further vertices from the other
r-2 old vertices.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {k r j : ℕ}

private theorem complete_degree_le (X P : Finset A) (s : ℕ) (small : P.card ≤ s) :
    linkDegree (powersetCard s X) P ≤ (X.card-P.card).choose (s-P.card) := by
  by_cases h : P ⊆ X
  · exact (card_filter_powersetCard_subset P X s h small).le
  have empty : (powersetCard s X).filter (P ⊆ ·) = ∅ :=
    filter_eq_empty_iff.mpr fun _ hf pf => h (pf.trans (mem_powersetCard.mp hf).1)
  simp [linkDegree, empty]

/-- One vertex outside the complete k-set completes another r-clique
at the cap given by `extraCliqueCost`. -/
theorem extra_clique_witness [Fintype A] (size : Fintype.card A = k+1)
    (lo : 2 ≤ j) (hi : j+1 ≤ r) (fit : r < k) :
    ∃ H : Finset (Finset A), Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = 1 → linkDegree H P ≤ extraCliqueCost k r j) ∧
      k.choose r < (cliques H j r).card := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (univ : Finset A).card by rw [card_univ, size]; omega)
  let X := (univ : Finset A).erase a
  have sx : X.card = k := by
    unfold X
    rw [card_erase_of_mem ha, card_univ, size, Nat.add_sub_cancel]
  obtain ⟨Y, ay, _, sy⟩ := exists_subsuperset_card_eq (subset_univ ({a} : Finset A))
    (show ({a} : Finset A).card ≤ r by rw [card_singleton]; omega)
    (by rw [card_univ, size]; omega)
  have mem : a ∈ Y := singleton_subset_iff.mp ay
  let H := powersetCard (j+1) X ∪ powersetCard (j+1) Y
  refine ⟨H, ?_, ?_, ?_⟩
  · intro F hf
    rcases mem_union.mp hf with h | h <;> exact (mem_powersetCard.mp h).2
  · intro P hp
    -- At the new vertex all edges lie in Y.
    by_cases ap : a ∈ P
    · have sub : H.filter (P ⊆ ·) ⊆ (powersetCard (j+1) Y).filter (P ⊆ ·) := by
        intro F hf
        obtain ⟨h, pf⟩ := mem_filter.mp hf
        rcases mem_union.mp h with h | h
        · exact False.elim (notMem_erase a _ ((mem_powersetCard.mp h).1 (pf ap)))
        exact mem_filter.mpr ⟨h, pf⟩
      refine (card_le_card sub).trans ((complete_degree_le Y P (j+1) (by omega)).trans ?_)
      rw [hp, sy, Nat.add_sub_cancel, extraCliqueCost]
      exact (Nat.choose_le_choose j (by omega : r-1 ≤ k-1)).trans (Nat.le_add_right _ _)
    -- At an old vertex each additional edge must also contain a.
    have sub : H.filter (P ⊆ ·) ⊆ (powersetCard (j+1) X).filter (P ⊆ ·) ∪
        (powersetCard (j+1) Y).filter (insert a P ⊆ ·) := by
      intro F hf
      obtain ⟨h, pf⟩ := mem_filter.mp hf
      rcases mem_union.mp h with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨h, pf⟩)
      by_cases af : a ∈ F
      · exact mem_union_right _ (mem_filter.mpr ⟨h, insert_subset af pf⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_erase.mpr ⟨subset_univ _, af⟩, (mem_powersetCard.mp h).2⟩, pf⟩)
    have pair : (insert a P).card = 2 := by rw [card_insert_of_notMem ap, hp]
    refine (card_le_card sub).trans ((card_union_le _ _).trans ((add_le_add
      (complete_degree_le X P (j+1) (by omega))
      (complete_degree_le Y (insert a P) (j+1) (by omega))).trans ?_))
    rw [pair, hp, sx, sy, Nat.add_sub_cancel, show j+1-2 = j-1 by omega, extraCliqueCost]
  · have old : powersetCard r X ⊆ cliques H j r := by
      intro F hf
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hf
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, sz⟩,
        (powersetCard_mono sub).trans subset_union_left⟩
    have extra : Y ∈ cliques H j r := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, sy⟩, subset_union_right⟩
    have fresh : Y ∉ powersetCard r X :=
      fun h => notMem_erase a _ ((mem_powersetCard.mp h).1 mem)
    calc
      k.choose r = (powersetCard r X).card := by rw [card_powersetCard, sx]
      _ < (cliques H j r).card := card_lt_card ⟨old, fun h => fresh (h extra)⟩

end Stars
