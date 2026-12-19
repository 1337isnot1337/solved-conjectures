import Conjectures.CoverProductParity

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

theorem parity_high (hs : D ⊆ V) (hc : D.card = 3) (hr : 3 ≤ r) (hv : 2*r ≤ V.card)
    (hn : V.card = (q+1)*r) : ¬ Covers V (parity V D r) (q+1) := by
  rintro ⟨M,hm,hl,hv'⟩
  have g := parity_system hs hc hr hv
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < D.card)
  obtain ⟨e,he,hxe⟩ := mem_all.mp (hv' (hs hx))
  have h₁ := (parity_mem.mp (hm he)).2.2
  have h₂ := card_pos.mpr (show (e ∩ D).Nonempty from ⟨x,mem_inter.mpr ⟨hxe,hx⟩⟩)
  have h₃ := card_sdiff_add_card_inter D e
  rw [inter_comm D e] at h₃
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (D \ e).card)
  obtain ⟨f,hf,hyf⟩ := mem_all.mp (hv' (hs (mem_sdiff.mp hy).1))
  have h₄ := (parity_mem.mp (hm hf)).2.2
  have h₅ := card_pos.mpr (show (f ∩ D).Nonempty from
    ⟨y,mem_inter.mpr ⟨hyf,(mem_sdiff.mp hy).1⟩⟩)
  have hd := g.partition hn hm hl hv' he hf (by grind)
  have hu := card_le_card (union_subset (inter_subset_right : e ∩ D ⊆ D)
    (inter_subset_right : f ∩ D ⊆ D))
  rw [card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)] at hu
  omega

/-- The exceptional product is attained whenever k is divisible by r. -/
theorem attain_divisible (hr : 3 ≤ r) (hq : 1 ≤ q) (hn : V.card = (q+1)*r) :
    ∃ E, Parameters V E r (q*r) (q+2) := by
  have hv : 2*r ≤ V.card := hn.symm ▸ Nat.mul_le_mul_right _ (by omega : 2 ≤ q+1)
  obtain ⟨D,hs,hc⟩ := exists_subset_card_eq (show 3 ≤ V.card by omega)
  have h : Bad V (parity V D r) r q (r-1) 1 := by
    refine ⟨parity_system hs hc hr hv,?_,parity_dense hc hr,parity_high hs hc hr hv hn,hr,hq,
      by omega⟩
    rw [hn,Nat.succ_mul]; omega
  exact ⟨_,h.exact (by rw [hn,Nat.succ_mul])⟩

end
end CoverProduct
