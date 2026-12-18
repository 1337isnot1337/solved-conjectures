import Conjectures.CoverProductWide

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def Centre (V : Finset α) (E : Finset (Finset α)) (r : ℕ) (D : Finset α) :=
  D ⊆ V ∧ D.card = r+1 ∧ Clique E r D

theorem TwoParts.centres (p : TwoParts V E r 1 D C) :
    Centre V E r D ∧ Centre V E r C :=
  ⟨⟨by rw [p.split];exact subset_union_left,p.first,p.left⟩,
    ⟨by rw [p.split];exact subset_union_right,p.second,p.right⟩⟩

/-- Any other centre takes at least three points from the opposite part. -/
theorem TwoParts.distance (p : TwoParts V E r 1 D C) (hf : AllFull V E r 2 1 1 1)
    (h : Centre V E r X) (hl : (X ∩ C).card ≤ 2) : X = D := by
  obtain ⟨hs,hc,hX⟩ := h
  have hd := p.first
  have ht := p.second
  have hv := p.split
  rw [hv] at hs
  by_cases h' : X ⊆ D
  · exact eq_of_subset_of_card_le h' (by omega)
  obtain ⟨z,hz,ho⟩ := not_subset.mp h'
  have hZ := (mem_union.mp (hs hz)).resolve_left ho
  have he := p.right.edge (erase_subset z C) (by rw [card_erase_of_mem hZ,ht];omega)
  obtain ⟨S,U,N,v⟩ := hf _ he
  have hD := v.keep p.left (by omega) (p.disjoint.mono_right (erase_subset _ _))
  have hS := v.rest.order
  rw [one_mul] at hS
  have hSD := eq_of_subset_of_card_le hD (by omega)
  have h1 := card_erase_add_one (mem_inter.mpr ⟨hz,hZ⟩)
  have h2 : X ∩ C.erase z = (X ∩ C).erase z := by ext;grind
  have h3 := card_sdiff_add_card_inter X (C.erase z)
  rw [h2] at h3
  have hu : r ≤ (X \ C.erase z).card := by omega
  have hr := v.orig.large
  obtain ⟨e,hE,hx,hh⟩ := (hX.mono (sdiff_subset : X \ C.erase z ⊆ X)).through
    (show z ∈ X \ C.erase z by grind) (by omega) hu
  have hF := v.live hE (disjoint_left.mpr fun _ h => (mem_sdiff.mp (hh h)).2) hx
  exact (ho (hSD.symm ▸ hF)).elim

theorem Bad.parts_near (g : Bad V E r 2 1 1) (hf : AllFull V E r 2 1 1 1)
    (hy : Y ⊆ V) (hc : Y.card = r+1) :
    ∃ D C, TwoParts V E r 1 D C ∧ (Y \ D).card ≤ 1 := by
  obtain ⟨e,he,hu⟩ := g.dense _ hy hc.ge
  obtain ⟨C,P,M,u⟩ := hf _ he
  have hh := u.excess
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  have ht := card_sdiff_add_card_eq_card hu
  rw [g.sys.uniform he] at ht
  have hl := card_le_card (show Y \ insert x e ⊆ Y \ e by grind)
  exact ⟨_,_,u.make_parts hx (u.replace hf he hx),by omega⟩

end
end CoverProduct
