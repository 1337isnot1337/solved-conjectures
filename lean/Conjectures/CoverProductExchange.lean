import Conjectures.CoverProductCore

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem sub_card (hs : X ⊆ U) (ht : Y ⊆ U) (h : X.card = Y.card) (hne : X ≠ Y) :
    ∃ Z ⊆ U, Z.card = X.card ∧ (X ∪ Z).card = X.card+1 ∧ (Z \ Y).card < (X \ Y).card := by
  have h1 : ¬ X ⊆ Y := fun a => hne (eq_of_subset_of_card_le a h.ge)
  have h2 : ¬ Y ⊆ X := fun a => hne (eq_of_subset_of_card_le a h.le).symm
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h2
  have hu : X ∪ insert y (X.erase x) = insert y X := by ext;grind
  refine ⟨insert y (X.erase x),insert_subset (ht hy) ((erase_subset _ _).trans hs),?_,?_,?_⟩
  · rw [card_insert_of_notMem (fun h => hy' (mem_erase.mp h).2),card_erase_add_one hx]
  · rw [hu,card_insert_of_notMem hy']
  have he : insert y (X.erase x) \ Y = (X \ Y).erase x := by ext;grind
  rw [he]
  exact card_lt_card (erase_ssubset (mem_sdiff.mpr ⟨hx,hx'⟩))

theorem near_step {X : Finset α} (hx : X ⊆ U) (hy : Y ⊆ U) (hc : X.card = Y.card)
    {P : Finset α → Prop} (h : P X) (h' : ¬ P Y) :
    ∃ A ⊆ U, ∃ B ⊆ U, A.card = X.card ∧ B.card = X.card ∧
      (A ∪ B).card = X.card+1 ∧ P A ∧ ¬ P B := by
  have hn : X ≠ Y := by rintro rfl;contradiction
  obtain ⟨Z,hz,hc',hu,hl⟩ := sub_card hx hy hc hn
  by_cases ht : P Z
  · obtain ⟨A,ha,B,hb,h1,h2,h3,h4,h5⟩ := near_step hz hy (hc'.trans hc) ht h'
    exact ⟨A,ha,B,hb,h1.trans hc',h2.trans hc',by omega,h4,h5⟩
  exact ⟨X,hx,Z,hz,rfl,hc',hu,h,ht⟩
termination_by (X \ Y).card

theorem disjoint_partner (hs : X ⊆ U) (hu : X.card+d ≤ U.card) :
    ∃ Y ⊆ U, Y.card = d ∧ Disjoint X Y := by
  have hc := card_sdiff_add_card_eq_card hs
  obtain ⟨Y,hy,hd⟩ := exists_subset_card_eq (show d ≤ (U \ X).card by omega)
  exact ⟨Y,hy.trans sdiff_subset,hd,disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hy h2)).2 h1⟩

end
end CoverProduct
