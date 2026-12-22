import Conjectures.CoverProductFragments

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

/-- Shrink a cover to any specified saving. New points in a covering
edge form the next piece, truncated if necessary. -/
theorem make_fragments (hs : M ⊆ E) (hl : k ≤ (unionOf M).card - M.card) :
    ∃ N, Fragments E N ∧ saving N = k ∧ unionOf N ⊆ unionOf M := by
  induction M using Finset.induction_on generalizing k with
  | empty =>
    have hk : k = 0 := by simpa using hl
    exact ⟨∅,empty_fragments E,by simp [saving,hk],Subset.rfl⟩
  | @insert e M hn ih =>
    have he := hs (mem_insert_self _ _)
    rw [union_insert,card_insert_of_notMem hn] at hl
    rw [union_insert]
    by_cases hk : k ≤ (unionOf M).card - M.card
    · obtain ⟨N,hN,hk',ht⟩ := ih ((subset_insert _ _).trans hs) hk
      exact ⟨N,hN,hk',ht.trans subset_union_right⟩
    let j := (unionOf M).card - M.card
    obtain ⟨N,hN,hj,ht⟩ := ih ((subset_insert _ _).trans hs) (le_rfl : j ≤ (unionOf M).card - M.card)
    have hi := card_union_add_card_inter e (unionOf M)
    have hc := card_sdiff_add_card_inter e (unionOf M)
    have hu : k-j+1 ≤ (e \ unionOf M).card := by unfold j;omega
    obtain ⟨A,ha,hc'⟩ := exists_subset_card_eq hu
    have hd : Disjoint A (unionOf N) := disjoint_left.mpr (by grind)
    have hw : 2 ≤ A.card := by unfold j at hc';omega
    obtain ⟨p,hp⟩ := hN.more (ha.trans sdiff_subset) he hw hd
    refine ⟨_,p,?_,?_⟩
    · rw [hp,hj,hc'];unfold j;omega
    rw [union_insert]
    exact union_subset_union (ha.trans sdiff_subset) ht

theorem forbidden_iff (g : System V E r) (ht : 1 ≤ t) :
    (∃ M, Fragments E M ∧ saving M = V.card+1-t) ↔ Covers V E (t-1) := by
  constructor
  · rintro ⟨M,p,h⟩
    exact p.low g h ht
  rintro ⟨M,hs,hc,h⟩
  have hv := card_le_card h
  obtain ⟨N,p,hN,_⟩ := make_fragments hs (show V.card+1-t ≤ (unionOf M).card - M.card by omega)
  exact ⟨N,p,hN⟩

end
end CoverProduct
