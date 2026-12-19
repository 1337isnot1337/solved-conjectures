import Conjectures.CoverProductLabels

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem three_labels (g : Blocks V M d h) (p : Cap V M I h)
    (ha : Label V I M d X a) (hb : Label V I M d Y b) (hc : Label V I M d Z c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (X ∩ Y ∩ Z).Nonempty := by
  obtain ⟨ha,hx,_,ha'⟩ := ha
  obtain ⟨hb,hy,_,hb'⟩ := hb
  obtain ⟨hc,hz,_,hc'⟩ := hc
  have h1 := card_erase_add_one ha
  have h2 := card_erase_add_one (show b ∈ I.erase a by grind)
  have h3 := card_erase_add_one (show c ∈ (I.erase a).erase b by grind)
  have hn := p.2.1
  have hl := g.triple ha' hb' hc'
  by_contra h
  have hs : (I.erase a ∪ X) ∩ (I.erase b ∪ Y) ∩ (I.erase c ∪ Z) ⊆
      ((I.erase a).erase b).erase c := by
    intro u hu
    have h' : u ∉ X ∩ Y ∩ Z := fun ht => h ⟨u,ht⟩
    grind
  have := card_le_card hs
  omega

theorem Blocks.no_cap (g : Blocks V M d h) (hh : 2 ≤ h) (p : Cap V M I h) : False := by
  have L := labels g p (by omega)
  have R := rigid_labels g p
  have hn := g.count
  have hi := p.2.1
  have ht := card_sdiff_add_card_eq_card p.1
  have hl := L.tight R
  have he : (V \ I).card = 2*d := by omega
  obtain ⟨X,Y,a,b,hx,hy,hab,hu⟩ := L.change R he.ge
  have ha := hx.1
  have hb := hy.1
  obtain ⟨c,hc,ho⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset α).card < I.card by
      have := card_insert_le a ({b} : Finset α)
      rw [card_singleton] at this
      omega)
  have hac : a ≠ c := by grind
  have hbc : b ≠ c := by grind
  obtain ⟨Z,hz⟩ := label_each g p hc
  have hY := L.flip R he hy
  obtain ⟨u,h1⟩ := three_labels g p hx hY hz hab hac hbc
  obtain ⟨v,h2⟩ := three_labels g p hx hY (L.flip R he hz) hab hac hbc
  have hcard := card_union_add_card_inter X Y
  have hd := card_sdiff_add_card_inter X Y
  have hX := hx.2.2.1
  have hY' := hy.2.2.1
  have hm := card_eq_one.mp (show (X \ Y).card = 1 by omega)
  obtain ⟨w,hw⟩ := hm
  have huw : u ∈ X \ Y := by grind
  have hvw : v ∈ X \ Y := by grind
  rw [hw] at huw hvw
  grind

theorem first_quotient (g : System V E r) (hd : Dense V E (r+h)) (hn : V.card = r+d+h)
    (hr : 3 ≤ r) (hs : d < r) (hh : 2 ≤ h) : Covers V E (1+h) := by
  by_contra hb
  have H : Bad V E r 1 d h := ⟨g,by rw [one_mul,hn],hd,hb,hr,le_rfl,hs⟩
  obtain ⟨I,hI⟩ := H.blocks.cap hh
  exact H.blocks.no_cap hh hI

end
end CoverProduct
