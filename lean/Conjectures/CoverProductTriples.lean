import Conjectures.CoverProductNoLarge
import Conjectures.CoverProductBoundary

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Bad.seven_adjacent (g : Bad V E 4 1 2 1)
    (ha : a ∈ V) (hb : b ∈ V) : Adj E a b := by
  by_cases he : a = b
  · subst b
    obtain ⟨e,he,hx⟩ := g.sys.through ha
    exact ⟨e,he,hx,hx⟩
  by_contra hn
  have s : Apart V E a b := ⟨ha,hb,he,hn⟩
  have := (s.first g).1
  omega

theorem Bad.omits_two (g : Bad V E 4 1 2 1) (hs : X ⊆ V) (hc : X.card = 2) :
    ∃ Z ∈ complements V E, Disjoint X Z := by
  obtain ⟨a,ha,b,hb,hne⟩ := some_two hc.ge
  have h := eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    (by rw [hc,card_insert_of_notMem (by simpa using hne),card_singleton])
  obtain ⟨e,he,hx,hy⟩ := g.seven_adjacent (hs ha) (hs hb)
  refine ⟨V \ e,mem_image_of_mem _ he,?_⟩
  rw [← h]
  exact disjoint_left.mpr (by grind)

/-- In the complementary triple system on seven points no pair can
occur twice. A third block avoiding that pair leaves a pair with no
permitted extension. -/
theorem Bad.unique_triple (g : Bad V E 4 1 2 1)
    (ha : A ∈ complements V E) (hb : B ∈ complements V E)
    (hc : 2 ≤ (A ∩ B).card) : A = B := by
  have hn := g.order
  have hh := g.blocks
  have hl := hh.size ha
  have hr := hh.size hb
  have hs : A ∩ B ⊆ V := inter_subset_left.trans (hh.inside ha)
  have ht := card_union_add_card_inter A B
  by_contra h
  have hu : ¬ A ⊆ B := fun h' => h (eq_of_subset_of_card_le h' (by omega))
  have hd : (A ∩ B).card < A.card := by
    by_contra! he
    have := eq_of_subset_of_card_le inter_subset_left he
    exact hu (by rw [← this];exact inter_subset_right)
  obtain ⟨Z,hz,ho⟩ := g.omits_two hs (by omega)
  have hZ := hh.size hz
  obtain ⟨x,hx⟩ := hh.meet ha hz
  obtain ⟨y,hy⟩ := hh.meet hb hz
  have hne : x ≠ y := by
    intro hxy
    subst y
    exact disjoint_left.mp ho (mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩)
      (mem_inter.mp hx).2
  have hi := two_cards (show x ∈ (A ∪ B) ∩ Z by grind)
    (show y ∈ (A ∪ B) ∩ Z by grind) hne
  have hj := card_union_add_card_inter (A ∪ B) Z
  have hk := card_sdiff_add_card_inter V (A ∪ B ∪ Z)
  have hm := card_le_card (inter_subset_right : V ∩ (A ∪ B ∪ Z) ⊆ A ∪ B ∪ Z)
  obtain ⟨T,hT,hc'⟩ := exists_subset_card_eq (show 2 ≤ (V \ (A ∪ B ∪ Z)).card by omega)
  obtain ⟨z,_,_,he⟩ := hh.pick (hT.trans sdiff_subset) hc'
  have ha' := hh.touch he (show Disjoint T A from disjoint_left.mpr (by grind)) ha
  have hb' := hh.touch he (show Disjoint T B from disjoint_left.mpr (by grind)) hb
  have hz' := hh.touch he (show Disjoint T Z from disjoint_left.mpr (by grind)) hz
  exact disjoint_left.mp ho (mem_inter.mpr ⟨ha',hb'⟩) hz'

end
end CoverProduct
