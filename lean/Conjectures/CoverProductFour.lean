import Conjectures.CoverProductMissed

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Blocks.row_shared (g : Blocks V M d 1) (hu : Hits M T)
    (hj : J ⊆ V \ T) (hc : J.card = d+2) (ha : a ∈ J) (_hb : b ∈ J) :
    ∃ x ∈ tones M T d (J.erase a), x ∈ tones M T d (J.erase b) := by
  have h := card_erase_add_one ha
  have hl : d ≤ ((J.erase a).erase b).card := by
    by_cases he : b ∈ J.erase a
    · have := card_erase_add_one he;omega
    rw [erase_eq_of_notMem he];omega
  obtain ⟨X,hx,ht⟩ := exists_subset_card_eq hl
  obtain ⟨x,h⟩ := g.paint hu hj (hx.trans ((erase_subset _ _).trans (erase_subset _ _))) ht
  exact ⟨x,h.add (hx.trans (erase_subset _ _)),h.add (by grind)⟩

theorem Blocks.two_tones (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card) (ht : T ⊆ V)
    (hu : Hits M T) (hj : J ⊆ V \ T) (hc : J.card = d+2) (a : α) (ha : a ∈ J)
    (hm : 2 ≤ (tones M T d J).card) : 2 ≤ (tones M T d (J.erase a)).card := by
  obtain ⟨x,hx,_⟩ := g.row_shared hu hj hc ha ha
  have hx' := tones_mono (erase_subset _ _) hx
  obtain ⟨y,hy,he⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset α).card < (tones M T d J).card by rw [card_singleton];omega)
  obtain ⟨z,hz,ho,_⟩ := g.missed hn ht hj hc hx' hy (by grind)
  obtain ⟨w,hw,hw'⟩ := g.row_shared hu hj hc ha hz
  exact two_cards hx hw (by grind)

theorem Blocks.row_four (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card) (ht : T ⊆ V)
    (hu : Hits M T) (hs : R ⊆ V \ T) (hc : R.card = d+1)
    (hm : 2 ≤ (tones M T d R).card) : 4 ≤ (tones M T d R).card := by
  by_contra! h
  have hl := card_union_le R (tones M T d R)
  have hw : R ∪ tones M T d R ⊆ V := union_subset (hs.trans sdiff_subset) (tones_sub.trans ht)
  obtain ⟨z,_,hh⟩ := g.outside (by omega) hw
  obtain ⟨a,ha,b,hb,hne⟩ := some_two hm
  have h : ∀ c ∈ tones M T d R, z = c ∨ z ∈ R := by
    intro c h'
    obtain ⟨X,hx,_,_,he⟩ := tone_mem.mp h'
    have := hh _ he (insert_subset (mem_union_right _ h') (hx.trans subset_union_left))
    grind
  have hz : z ∈ R := by
    have := h a ha
    have := h b hb
    grind
  obtain ⟨x,hx⟩ := g.paint hu hs (erase_subset z R) (by rw [card_erase_of_mem hz,hc];omega)
  have ht' := hx.add (erase_subset _ _)
  have := hh _ hx.2.2.2
    (insert_subset (mem_union_right _ ht') ((erase_subset _ _).trans subset_union_left))
  have := hx.2.2.1
  grind

end
end CoverProduct
