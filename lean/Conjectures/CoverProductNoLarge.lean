import Conjectures.CoverProductAdjacentRows

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Blocks.row_distinct (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card) (hd : d ≤ 6)
    (hs : R ⊆ V \ T) (hc : R.card = d+1) (hx : Paint M T R d X a)
    (hy : Paint M T R d Y a) : X = Y := by
  obtain ⟨hX,h1,ha,he⟩ := hx
  obtain ⟨hY,h2,_,hf⟩ := hy
  have h : a ∉ R := fun h => (mem_sdiff.mp (hs h)).2 ha
  have hl := card_le_card (union_subset hX hY)
  have hi := card_union_add_card_inter X Y
  have hu := card_le_card (show insert a (X ∩ Y) ⊆ insert a X ∩ insert a Y by grind)
  rw [card_insert_of_notMem (by grind)] at hu
  have heq := g.separate hn hd he hf (by omega)
  ext x
  have h' : x ∈ insert a X ↔ x ∈ insert a Y := by rw [heq]
  grind

theorem Blocks.row_all (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card) (hd : d ≤ 6)
    (ht : T ∈ M) (hs : R ⊆ V \ T) (hc : R.card = d+1) : T ⊆ tones M T d R := by
  classical
  have h : ∀ X ∈ R.powersetCard d, ∃ a, Paint M T R d X a := by
    intro X hx
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp hx
    exact g.paint (g.hits ht) hs h1 h2
  have hne : Nonempty α := by
    have hm := g.size ht
    obtain ⟨x,_⟩ := card_pos.mp (by omega : 0 < T.card)
    exact ⟨x⟩
  choose! f hf using h
  have hi : Set.InjOn f (↑(R.powersetCard d) : Set (Finset α)) := by
    intro X hx Y hy he
    exact g.row_distinct hn hd hs hc (hf X hx) (by rw [he];exact hf Y hy)
  have hu : (R.powersetCard d).image f ⊆ tones M T d R := by
    intro a ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    exact tone_mem.mpr ⟨X,hf _ hx⟩
  have hl := card_le_card hu
  rw [card_image_of_injOn hi,card_powersetCard,hc,Nat.choose_succ_self_right] at hl
  exact (eq_of_subset_of_card_le tones_sub (by rw [g.size ht];exact hl)).symm.subset

/-- The palette count first forces any two blocks to share at most d−1
points. But then the d-subsets of each row use all the colours, whereas
some row must miss two. No identification of points is needed. -/
theorem Blocks.large (g : Blocks V M d 1) (hd : d ≤ 6) : V.card < 2*d+4 := by
  by_contra! hn
  obtain ⟨T,ht⟩ := g.exists_block
  obtain ⟨_,h⟩ := g.all_minimal hn hd ht
  have hs := g.inside ht
  have hc := g.size ht
  have := card_sdiff_add_card_eq_card hs
  obtain ⟨J,hj,hc'⟩ := exists_subset_card_eq (show d+2 ≤ (V \ T).card by omega)
  obtain ⟨a,ha,b,hb,hne⟩ := some_two (g.every_palette hn hs hc.le h hj hc')
  obtain ⟨z,hz,ho,_⟩ := g.missed hn hs hj hc' ha hb hne
  exact ho (g.row_all hn hd ht ((erase_subset z J).trans hj)
    (by rw [card_erase_of_mem hz,hc'];omega) (tones_sub ha))

end
end CoverProduct
