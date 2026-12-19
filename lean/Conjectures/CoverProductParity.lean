import Conjectures.CoverProductException

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

def parity (V D : Finset α) (r : ℕ) :=
  (V.powersetCard r).filter (fun A => (A ∩ D).card = 0 ∨ (A ∩ D).card = 2)

theorem parity_mem : A ∈ parity V D r ↔
    A ⊆ V ∧ A.card = r ∧ ((A ∩ D).card = 0 ∨ (A ∩ D).card = 2) := by
  simp [parity,and_assoc]

theorem parity_system (hs : D ⊆ V) (hc : D.card = 3) (hr : 3 ≤ r) (hv : 2*r ≤ V.card) :
    System V (parity V D r) r := by
  refine ⟨fun _ h => (parity_mem.mp h).1,fun _ h => (parity_mem.mp h).2.1,fun x hx => ?_⟩
  have hn := card_sdiff_add_card_eq_card hs
  let X := ({x} : Finset α)
  have hh : X.card = 1 := card_singleton _
  obtain ⟨Y,hy,hu,hk⟩ := exists_subsuperset_card_eq (inter_subset_right : X ∩ D ⊆ D)
    ((card_le_card inter_subset_left).trans (by omega : X.card ≤ 2)) (by omega)
  obtain ⟨Z,hz,hw,hZ⟩ := exists_subsuperset_card_eq (show X \ D ⊆ V \ D by unfold X;grind)
    ((card_le_card sdiff_subset).trans (by omega : X.card ≤ r-2)) (by omega)
  have hd : Disjoint Y Z := disjoint_left.mpr (by grind)
  refine ⟨Y ∪ Z,parity_mem.mpr ⟨by grind,?_,Or.inr ?_⟩,?_⟩
  · rw [card_union_of_disjoint hd];omega
  · rwa [show (Y ∪ Z) ∩ D = Y by ext;grind]
  have : x ∈ X := mem_singleton_self _
  grind

theorem parity_dense (hc : D.card = 3) (hr : 3 ≤ r) : Dense V (parity V D r) (r+1) := by
  intro U hu hU
  obtain ⟨A,ha,hA⟩ := exists_subset_card_eq hU
  have hi := (card_le_card (inter_subset_right : A ∩ D ⊆ D)).trans hc.le
  have hs := card_sdiff_add_card_inter A D
  by_cases h : (A ∩ D).card = 0 ∨ (A ∩ D).card = 2
  · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (A \ D).card)
    have hx' := (mem_sdiff.mp hx).1
    refine ⟨A.erase x,parity_mem.mpr ⟨(erase_subset _ _).trans (ha.trans hu),?_,?_⟩,
      (erase_subset _ _).trans ha⟩
    · rw [card_erase_of_mem hx'];omega
    rwa [show A.erase x ∩ D = A ∩ D by ext;grind]
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (A ∩ D).card)
  refine ⟨A.erase x,parity_mem.mpr ⟨(erase_subset _ _).trans (ha.trans hu),?_,?_⟩,
    (erase_subset _ _).trans ha⟩
  · rw [card_erase_of_mem (mem_inter.mp hx).1];omega
  rw [show A.erase x ∩ D = (A ∩ D).erase x by ext;grind,card_erase_of_mem hx]
  omega

end
end CoverProduct
