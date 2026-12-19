import Conjectures.CoverProductFour
import Conjectures.CoverProductCounting
import Mathlib.Tactic.IntervalCases

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Blocks.palette_count (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card)
    (ht : T ⊆ V) (hu : Hits M T) (hj : J ⊆ V \ T) (hc : J.card = d+2)
    (hm : 2 ≤ (tones M T d J).card) : (tones M T d J).card.choose 2 ≤
      (d+2) * (((tones M T d J).card - 4).choose 2) := by
  let Z := tones M T d J
  let F := fun a => (Z \ tones M T d (J.erase a)).powersetCard 2
  have hs : Z.powersetCard 2 ⊆ J.biUnion F := by
    intro Y hy
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hy
    obtain ⟨x,hx,y,hy,hne⟩ := some_two he.ge
    have he' := eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [he,card_insert_of_notMem (by simpa using hne),card_singleton])
    obtain ⟨a,ha,h1,h2⟩ := g.missed hn ht hj hc (hs hx) (hs hy) hne
    refine mem_biUnion.mpr ⟨a,ha,mem_powersetCard.mpr ⟨?_,he⟩⟩
    intro z hz
    have hm := hs hz
    rw [← he'] at hz
    exact mem_sdiff.mpr ⟨hm,by grind⟩
  have he : ∀ a ∈ J, (F a).card ≤ (Z.card-4).choose 2 := by
    intro a ha
    have hl := g.two_tones hn ht hu hj hc a ha hm
    have ha' := g.row_four hn ht hu ((erase_subset a J).trans hj)
      (by rw [card_erase_of_mem ha,hc];omega) hl
    have hsub : tones M T d (J.erase a) ⊆ Z := tones_mono (erase_subset a J)
    have hh := card_sdiff_add_card_eq_card hsub
    unfold F
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (by omega)
  have h := (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ he)
  rw [card_powersetCard,hc] at h
  exact h

theorem seven_arithmetic (hm : 2 ≤ m) (hd : d ≤ 6)
    (hl : m.choose 2 ≤ (d+2)*((m-4).choose 2)) : 7 ≤ m := by
  by_contra! h
  have ht := hl.trans (Nat.mul_le_mul_right _ (show d+2 ≤ 8 by omega))
  revert ht
  interval_cases m <;> decide +kernel

theorem Blocks.seven (g : Blocks V M d 1) (hn : 2*d+4 ≤ V.card)
    (ht : T ⊆ V) (ht' : T.card ≤ d+1) (h : Minimal M T) (hd : d ≤ 6) : 7 ≤ T.card := by
  have hl := card_sdiff_add_card_eq_card ht
  obtain ⟨J,hj,hc,hm⟩ := palette_exists (h.lists g ht) (by omega)
  have h7 := seven_arithmetic hm hd (g.palette_count hn ht h.hits hj hc hm)
  exact h7.trans (card_le_card tones_sub)

end
end CoverProduct
