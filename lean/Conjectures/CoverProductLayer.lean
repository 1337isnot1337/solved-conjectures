import Conjectures.CoverProductTiling

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def layer (V : Finset α) (E : Finset (Finset α)) (r : ℕ) (C J : Finset α) :=
  (centres V E r).filter (fun X => X \ C ⊆ J ∧ (X ∩ C).card = 3)

theorem TwoParts.layer_iff (p : TwoParts V E r 1 D C) (hf : AllFull V E r 2 1 1 1)
    (hj : J ⊆ D) (hj' : J.card+1 = r) (hy : Y ⊆ C) (hy' : Y.card = 2) :
    (X ∈ layer V E r C J ∧ Y ∈ (X ∩ C).powersetCard 2) ↔
      X ∈ CoverProduct.centres V E r ∧ J ∪ Y ∈ ball V X := by
  have hl := p.centres.1.1
  have hr := p.centres.2.1
  have hv := union_subset (hj.trans hl) (hy.trans hr)
  have hd := p.disjoint.mono_left hj
  have hn := card_union_of_disjoint (hd.mono_right hy)
  constructor
  · rintro ⟨hx,hyx⟩
    obtain ⟨hX,ht,hc⟩ := mem_filter.mp hx
    obtain ⟨hu,ho,_⟩ := centres_mem.mp hX
    obtain ⟨hs,_⟩ := mem_powersetCard.mp hyx
    have h1 := card_sdiff_add_card_eq_card hs
    have h2 := card_le_card (show X \ (J ∪ Y) ⊆ (X ∩ C) \ Y by grind)
    refine ⟨hX,(ball_mem hu).mpr ⟨hv,by omega,?_⟩⟩
    rw [card_sdiff_comm (by omega : (J ∪ Y).card = X.card)]
    omega
  rintro ⟨hx,ht⟩
  obtain ⟨hs,hc,_⟩ := centres_mem.mp hx
  obtain ⟨_,he,hh⟩ := (ball_mem hs).mp ht
  have ht' : 3 ≤ (X ∩ C).card := by
    by_contra! h
    have heq := p.distance hf (centres_mem.mp hx) (by omega)
    subst X
    have hsub : Y ⊆ (J ∪ Y) \ D :=
      fun _ hu => mem_sdiff.mpr ⟨mem_union_right _ hu,disjoint_left.mp p.disjoint.symm (hy hu)⟩
    have := card_le_card hsub
    omega
  rw [card_sdiff_comm he] at hh
  have hsub : (X ∩ C) \ Y ⊆ X \ (J ∪ Y) := by
    intro z hz
    have h : z ∈ C → z ∉ J := fun h => disjoint_left.mp hd.symm h
    grind
  have hc1 := card_le_card hsub
  have hc2 := card_sdiff_add_card_inter (X ∩ C) Y
  have hc3 := card_le_card (inter_subset_right : X ∩ C ∩ Y ⊆ Y)
  have hEq := eq_of_subset_of_card_le hsub (by omega)
  have hEq' := eq_of_subset_of_card_le (inter_subset_right : X ∩ C ∩ Y ⊆ Y) (by omega)
  have h1 : X \ C ⊆ J := by
    intro z hz
    by_contra h
    have h' : z ∈ X \ (J ∪ Y) := by grind
    rw [← hEq] at h'
    grind
  have h2 : Y ⊆ X ∩ C := by rw [← hEq'];exact inter_subset_left
  exact ⟨mem_filter.mpr ⟨hx,h1,by omega⟩,mem_powersetCard.mpr ⟨h2,hy'⟩⟩

end
end CoverProduct
