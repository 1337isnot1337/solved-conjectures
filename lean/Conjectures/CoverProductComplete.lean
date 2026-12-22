import Conjectures.CoverProductCapacity
import Conjectures.CoverProductDense

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
omit [DecidableEq α] in
theorem complete_system (hr : 0 < r) (hv : r ≤ V.card) : System V (V.powersetCard r) r := by
  refine ⟨fun _ he => (mem_powersetCard.mp he).1,
    fun _ he => (mem_powersetCard.mp he).2,fun x hx => ?_⟩
  obtain ⟨e,he,hs,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by rw [card_singleton];omega : ({x} : Finset α).card ≤ r) hv
  exact ⟨e,mem_powersetCard.mpr ⟨hs,hc⟩,singleton_subset_iff.mp he⟩

omit [DecidableEq α] in
theorem complete_dense (V : Finset α) (r : ℕ) : Dense V (V.powersetCard r) r := by
  intro U hu hc
  obtain ⟨e,he,hs⟩ := exists_subset_card_eq hc
  exact ⟨e,mem_powersetCard.mpr ⟨he.trans hu,hs⟩,he⟩

omit [DecidableEq α] in
theorem meet_complete (hs : U ⊆ V) (hc : V.card < U.card + r) :
    Hits (V.powersetCard r) U := by
  classical
  intro e he
  obtain ⟨he,ht⟩ := mem_powersetCard.mp he
  have hl := card_le_card (union_subset hs he)
  have hi := card_union_add_card_inter U e
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (U ∩ e).card)
  exact ⟨x,(mem_inter.mp hx).2,(mem_inter.mp hx).1⟩

theorem complete_parameters (hr : 0 < r) (hv : r ≤ V.card) (hk : k+r = V.card+1) :
    Parameters V (V.powersetCard r) r k (V.card ⌈/⌉ r) := by
  have g := complete_system hr hv
  obtain ⟨T,hs,hc⟩ := exists_subset_card_eq (show k ≤ V.card by omega)
  refine ⟨g,⟨⟨T,hs,meet_complete hs (by omega),hc⟩,?_⟩,
    g.complete_number (complete_dense _ _) hr hv⟩
  intro A ha ht
  have := dense_hit (complete_dense V r) ha ht
  omega

theorem force_complete (g : Parameters V E r k t) (hr : 0 < r)
    (hv : r ≤ V.card) (hk : k+r = V.card+1) :
    E = V.powersetCard r ∧ t = V.card ⌈/⌉ r := by
  have hd := g.1.density g.2.1 hk.symm
  have hc := g.1.complete_number hd hr hv
  exact ⟨g.1.complete hd,le_antisymm (g.2.2.2 _ hc.1) (hc.2 _ g.2.2.1)⟩

end
end CoverProduct
