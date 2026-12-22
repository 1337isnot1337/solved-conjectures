import Conjectures.CoverProductTwoParts

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem TwoParts.wide (p : TwoParts V E r d D C) (hf : Forced V E r d)
    (hr : 3 ≤ r) (hd : 2 ≤ d) : False := by
  have hl := p.first
  have ht := p.second
  have hv := p.split
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (show r ≤ C.card by omega)
  have hA := p.right.edge ha hc
  have hs := p.disjoint.mono_right ha
  obtain ⟨R,P,M,u⟩ := hf _ hA D p.left (by omega) hs
  have hD := u.keep p.left (by omega) hs
  have hR := u.rest.order
  rw [one_mul] at hR
  obtain ⟨c,hu,ho⟩ := exists_mem_notMem_of_card_lt_card (show D.card < R.card by omega)
  have hc' := (mem_sdiff.mp (u.core hu)).1
  rw [hv] at hc'
  have hC := (mem_union.mp hc').resolve_left ho
  have hX := insert_subset hu hD
  obtain ⟨G,hG,hcG,hGD⟩ := (u.clique.mono hX).through (mem_insert_self _ _) (by omega)
    (by rw [card_insert_of_notMem ho,hl];omega)
  have hy : Disjoint (C.erase c) G := by
    refine disjoint_left.mpr fun _ hy hz => ?_
    exact disjoint_left.mp p.disjoint.symm (mem_erase.mp hy).2
      ((mem_insert.mp (hGD hz)).resolve_left (mem_erase.mp hy).1)
  have hm := card_erase_add_one hC
  have hY := p.right.mono (erase_subset c C)
  obtain ⟨S,U,N,v⟩ := hf _ hG (C.erase c) hY (by omega) hy
  have hS := v.rest.order
  rw [one_mul] at hS
  have hZ := v.keep hY (by omega) hy
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (show (C.erase c).card < S.card by omega)
  obtain ⟨hzV,hzG⟩ := mem_sdiff.mp (v.core hz)
  rw [hv] at hzV
  have hzD : z ∈ D := by grind
  have hW := insert_subset hz hZ
  obtain ⟨e,he,hez,hew⟩ := (v.clique.mono hW).through (mem_insert_self _ _) (by omega)
    (by rw [card_insert_of_notMem hz'];omega)
  exact p.exclude hf (by omega) hzD he (hew.trans (by grind)) hez

theorem Bad.not_full (g : Bad V E r 2 d 1) (hd : 2 ≤ d)
    (hf : AllFull V E r 2 d 1 1) : False := by
  obtain ⟨D,C,p⟩ := g.parts hf
  exact p.wide (fun A ha _ _ _ _ => hf A ha) g.large hd

end
end CoverProduct
