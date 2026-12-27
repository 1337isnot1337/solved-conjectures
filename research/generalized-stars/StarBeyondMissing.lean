import StarBeyondDefs

/-! # Missing edges in a component of order k+1 -/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {X Y V : Finset A}
    {k r j s l D : ℕ}

private theorem extra_clique_cost {x y : A} (xy : x ≠ y)
    (sx : X.card = r) (sy : Y.card = k)
    (xx : x ∈ X) (yx : y ∈ X) (xy' : x ∉ Y) (yy : y ∈ Y)
    (lo : 1 ≤ j) (fullX : powersetCard (j+1) X ⊆ H) (fullY : powersetCard (j+1) Y ⊆ H) :
    extraCliqueCost k r j ≤ linkDegree H {y} := by
  let old := (powersetCard (j+1) Y).filter ({y} ⊆ ·)
  let newEdges := (powersetCard (j+1) X).filter ({x,y} ⊆ ·)
  have dis : Disjoint old newEdges := by
    apply disjoint_left.mpr
    intro F hf hg
    exact xy' ((mem_powersetCard.mp (mem_filter.mp hf).1).1
      ((mem_filter.mp hg).2 (mem_insert_self _ _)))
  have sub : old ∪ newEdges ⊆ H.filter ({y} ⊆ ·) := by
    intro F hf
    rcases mem_union.mp hf with h | h
    · exact mem_filter.mpr ⟨fullY (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    exact mem_filter.mpr ⟨fullX (mem_filter.mp h).1, (subset_insert _ _).trans (mem_filter.mp h).2⟩
  have cost := card_le_card sub
  rw [card_union_of_disjoint dis] at cost
  have pair : ({x,y} : Finset A) ⊆ X := insert_subset xx (singleton_subset_iff.mpr yx)
  unfold old newEdges at cost
  rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr yy) (by simp),
    card_filter_powersetCard_subset _ _ _ pair (by rw [card_pair xy]; omega),
    card_singleton, card_pair xy, sx, sy, Nat.add_sub_cancel,
    show j+1-2 = j-1 by omega] at cost
  exact cost

/-- No vertex lies in all missing edges. Otherwise the other k vertices are
complete, and a clique covering the vertex raises the degree of each
of its other members to at least the extra-clique threshold. -/
theorem missing_point (sv : V.card = k+1) (lo : 2 ≤ j) (hi : j+1 ≤ r)
    (_fit : r < k) (cost : D < extraCliqueCost k r j)
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D)
    (cover : ∀ x ∈ V, ∃ F ⊆ V, x ∈ F ∧ F.card = r ∧ powersetCard (j+1) F ⊆ H) :
    ∀ x ∈ V, ∃ T ∈ missingInside H V (j+1), x ∉ T := by
  intro x xv
  by_contra all
  have complete : powersetCard (j+1) (V.erase x) ⊆ H := by
    intro T ht
    by_contra out
    exact all ⟨T, mem_sdiff.mpr ⟨powersetCard_mono (erase_subset x V) ht, out⟩,
      fun xt => notMem_erase x V ((mem_powersetCard.mp ht).1 xt)⟩
  obtain ⟨F, fv, xf, sf, full⟩ := cover x xv
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (F.erase x).card by
    rw [card_erase_of_mem xf, sf]; omega)
  obtain ⟨yx, yf⟩ := mem_erase.mp hy
  have sk : (V.erase x).card = k := by rw [card_erase_of_mem xv, sv, Nat.add_sub_cancel]
  have pay := extra_clique_cost yx.symm sf sk xf yf (notMem_erase x V)
    (mem_erase.mpr ⟨yx, fv yf⟩) (by omega) full complete
  exact (not_le_of_gt cost) (pay.trans (degree {y} (card_singleton _)))

end Stars
