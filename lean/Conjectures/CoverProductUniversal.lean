import Conjectures.CoverProductTwoColours

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Apart.reaches (s : Apart V E a b) (g : Bad V E r q d 1)
    (hc : c ∈ rest V a b) : Adj E a c := by
  obtain ⟨hv,h1,h2⟩ := rest_mem.mp hc
  have hd := (s.reserved g).1
  have hr := g.large
  obtain ⟨e,he,ha⟩ := g.sys.through s.left
  have hn : b ∉ e := fun hb => s.separate ⟨e,he,ha,hb⟩
  by_contra h
  have hnc : c ∉ e := fun h' => h ⟨e,he,ha,h'⟩
  have hs := insert_subset s.right (singleton_subset_iff.mpr hv)
  have hh : Disjoint e {b,c} := disjoint_left.mpr (by grind)
  obtain ⟨T,ht,hp,hu,hj⟩ := g.extend_pack (g.sys.one he) (g.sys.inside he) hs hh g.pos
    (by have := card_insert_le b ({c} : Finset α);rw [card_singleton] at this;omega)
  have hU := card_sdiff_add_card_eq_card ht
  rw [hp.2] at hU
  have hv' := g.order
  have ha' := hu ha
  have hk : (insert a (V \ T)).card = r+1 := by
    rw [card_insert_of_notMem (by grind)]
    omega
  obtain ⟨f,hf,ht'⟩ := g.dense _ (insert_subset s.left sdiff_subset) hk.ge
  have hnb : b ∉ T := fun hb => disjoint_left.mp hj hb (by simp)
  have hnc' : c ∉ T := fun h' => disjoint_left.mp hj h' (by simp)
  have hb : b ∈ insert a (V \ T) := mem_insert_of_mem (mem_sdiff.mpr ⟨s.right,hnb⟩)
  have hc' : c ∈ insert a (V \ T) := by grind
  have hF := g.sys.uniform hf
  by_cases hh : a ∈ f
  · have hb' : b ∉ f := fun h' => s.separate ⟨f,hf,hh,h'⟩
    have hc'' : c ∉ f := fun h' => h ⟨f,hf,hh,h'⟩
    have hi : insert b (insert c f) ⊆ insert a (V \ T) := insert_subset hb (insert_subset hc' ht')
    have := card_le_card hi
    rw [card_insert_of_notMem (by grind),card_insert_of_notMem hc''] at this
    omega
  have hf' := eq_of_subset_of_card_le (show f ⊆ V \ T by grind) (by omega)
  exact g.high ((hp.1.extend hf).weaken (by rw [hf'];grind) le_rfl)

theorem Apart.universal (s : Apart V E a b) (g : Bad V E r q d 1)
    (hx : x ∈ rest V a b) : Universal V E x := by
  refine ⟨(rest_mem.mp hx).1,fun y hy => ?_⟩
  by_cases h1 : y = a
  · subst y; exact (s.reaches g hx).symm
  by_cases h2 : y = b
  · subst y
    exact (s.symm.reaches g (by rw [rest_mem] at hx ⊢;grind : x ∈ rest V b a)).symm
  have hY : y ∈ rest V a b := rest_mem.mpr ⟨hy,h1,h2⟩
  have hl := g.large
  obtain ⟨e,he,hh⟩ := s.colors g (insert_subset hx (singleton_subset_iff.mpr hY))
    (by have := card_insert_le x ({y} : Finset α);rw [card_singleton] at this;omega)
  exact ⟨e,he,hh (by simp),hh (by simp)⟩

end
end CoverProduct
