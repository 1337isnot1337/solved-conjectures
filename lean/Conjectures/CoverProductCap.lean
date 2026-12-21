import Conjectures.CoverProductPin

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Tip.protect (t : Tip M H a y) (g : Blocks V M d h) (hc : H.card = h)
    (ha : a ∈ H) (hb : b ∈ H) (hne : a ≠ b) (hd : D ∈ M) (ho : b ∉ D) : y ∈ D := by
  obtain ⟨B,hB,C,hC,_,_,he⟩ := t.paired
  have hl := g.triple hB hC hd
  rw [he] at hl
  have hn := card_erase_add_one ha
  have ht := card_erase_add_one (show b ∈ H.erase a by grind)
  by_contra hn'
  have := card_le_card (show insert y (H.erase a) ∩ D ⊆ (H.erase a).erase b by grind)
  omega

theorem Tip.same (t : Tip M H a y) (t' : Tip M H b z) (g : Blocks V M d h)
    (hc : H.card = h) (ha : a ∈ H) (hb : b ∈ H) (hne : a ≠ b) : y = z := by
  obtain ⟨B,hB,C,hC,h1,h2,he⟩ := t'.paired
  have hy := mem_inter.mpr ⟨t.protect g hc ha hb hne hB h1,t.protect g hc ha hb hne hC h2⟩
  rw [he] at hy
  exact (mem_insert.mp hy).resolve_right fun h => t.outside (mem_erase.mp h).2

def Cap (V : Finset α) (M : Finset (Finset α)) (I : Finset α) (h : ℕ) :=
  I ⊆ V ∧ I.card = h+1 ∧ ∀ B ∈ M, h ≤ (I ∩ B).card

theorem Blocks.cap (g : Blocks V M d h) (hh : 2 ≤ h) : ∃ I, Cap V M I h := by
  obtain ⟨H,hH⟩ := g.pin
  have hc := hH.2.1
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < H.card)
  obtain ⟨b,hb,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset α).card < H.card by rw [card_singleton];omega)
  have hab : a ≠ b := by grind
  obtain ⟨y,hy,ty⟩ := g.tip hH ha
  obtain ⟨z,_,tz⟩ := g.tip hH hb
  have he := ty.same tz g hc ha hb hab
  subst z
  refine ⟨insert y H,insert_subset hy hH.1,by rw [card_insert_of_notMem ty.outside,hc],?_⟩
  intro B hB
  by_cases h' : H ⊆ B
  · rw [← hc];exact card_le_card (subset_inter (subset_insert _ _) h')
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h'
  have hys : y ∈ B := by
    by_cases he : x = a
    · exact tz.protect g hc hb hx (by grind) hB hx'
    exact ty.protect g hc ha hx (Ne.symm he) hB hx'
  have hl := hH.2.2 _ hB
  have he : insert y H ∩ B = insert y (H ∩ B) := by ext;grind
  rw [he,card_insert_of_notMem (fun h => ty.outside (mem_inter.mp h).1)]
  omega

end
end CoverProduct
