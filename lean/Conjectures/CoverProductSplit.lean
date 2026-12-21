import Conjectures.CoverProductColour

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
variable {β : Type*} {L : Finset α → β → Prop}

/-- In the tight case one prescribed point suffices to separate two colours. -/
theorem Lists.split_at (g : Lists U d L) (hr : Rigidity L) (hn : U.card = 2*d)
    (hx : x ∈ U) : ∃ A B u v, L A u ∧ L B v ∧ u ≠ v ∧ A ∩ B ⊆ {x} := by
  obtain ⟨X,Y,u,v,hu,hv,he,hc⟩ := g.change hr hn.ge
  obtain ⟨hs,hX⟩ := g.valid hu
  obtain ⟨ht,hY⟩ := g.valid hv
  have hi := card_union_add_card_inter X Y
  have h1 := card_sdiff_add_card_inter X Y
  have hn' := card_sdiff_comm (hX.trans hY.symm)
  by_cases hxy : x ∈ X ∩ Y
  · have hp : x ∈ X ∪ Y := mem_union_left _ (mem_inter.mp hxy).1
    have hk := card_erase_add_one hp
    obtain ⟨w,hw⟩ := g.total _ ((erase_subset x _).trans (union_subset hs ht)) (by omega)
    by_cases h : u = w
    · exact ⟨Y,_,v,w,hv,g.flip hr hn hw,by grind,by grind⟩
    exact ⟨X,_,u,w,hu,g.flip hr hn hw,h,by grind⟩
  by_cases hx' : x ∈ X ∪ Y
  · rcases mem_union.mp hx' with h | h
    · have ht' := eq_of_subset_of_card_le (singleton_subset_iff.mpr
        (show x ∈ X \ Y by grind)) (by rw [card_singleton];omega)
      exact ⟨X,_,u,v,hu,g.flip hr hn hv,he,by grind⟩
    have ht' := eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (show x ∈ Y \ X by grind)) (by rw [card_singleton];omega)
    exact ⟨Y,_,v,u,hv,g.flip hr hn hu,he.symm,by grind⟩
  have hT : insert x (X ∩ Y) ⊆ U := by grind
  obtain ⟨w,hw⟩ := g.total _ hT (by rw [card_insert_of_notMem hxy];omega)
  by_cases h : u = w
  · exact ⟨_,_,w,v,hw,g.flip hr hn hv,by grind,by grind⟩
  exact ⟨_,_,w,u,hw,g.flip hr hn hu,Ne.symm h,by grind⟩

end
end CoverProduct
