import Conjectures.CoverProductDyes

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Apart.pack_pair (s : Apart V E a b) (g : Bad V E r q d 1) (hq : 2 ≤ q) :
    ∃ T ⊆ V, Packed E r q T ∧ a ∈ T ∧ b ∈ T := by
  have hn := g.order
  have hl := s.count
  have hr := Nat.mul_le_mul_right r hq
  have hd := g.residue
  have := g.large
  obtain ⟨X,Y,x,y,hx,hy,hne,ht⟩ := (s.tints g).different (by omega)
  obtain ⟨hX,_,hx,h1⟩ := hx
  obtain ⟨hY,_,hy,h2⟩ := hy
  have hu : Disjoint (insert x X) (insert y Y) := by
    refine disjoint_left.mpr ?_
    intro z hz ht'
    have ho : z ∈ X → z ∉ Y := fun h => disjoint_left.mp ht h
    have hlx : z ∈ X → z ≠ a ∧ z ≠ b := fun h => (rest_mem.mp (hX h)).2
    have hly : z ∈ Y → z ≠ a ∧ z ≠ b := fun h => (rest_mem.mp (hY h)).2
    grind
  obtain ⟨T,hs,hp,hT⟩ := g.grow ((g.sys.one h1).add (g.sys.one h2) hu)
    (union_subset (g.sys.inside h1) (g.sys.inside h2)) hq
  exact ⟨T,hs,hp,hT (by grind),hT (by grind)⟩

theorem Apart.reserved (s : Apart V E a b) (g : Bad V E r q d 1) :
    d+1 = r ∧ ∃ X ⊆ rest V a b, X.card = r ∧ ∀ v ∈ X, Loose V E q v := by
  have hr := g.large
  by_cases hq : q = 1
  · subst q
    obtain ⟨hd,h⟩ := s.first g
    have hc := s.count
    have hn := g.order
    rw [one_mul] at hn
    obtain ⟨X,hx,he⟩ := exists_subset_card_eq (show r ≤ (rest V a b).card by omega)
    exact ⟨hd,X,hx,he,fun _ hy => h _ (hx hy)⟩
  have hp := g.pos
  obtain ⟨T,hs,ht,ha,hb⟩ := s.pack_pair g (by omega)
  have hu : V \ T ⊆ rest V a b := by unfold rest;grind
  have hn := g.order
  have hd := g.small
  have hc := card_sdiff_add_card_eq_card hs
  rw [ht.2] at hc
  have he : d+1 = r := by
    by_contra h
    obtain ⟨e,he,h'⟩ := s.colors g hu (by omega)
    exact g.high ((ht.1.extend he).weaken (by grind) le_rfl)
  refine ⟨he,_,hu,by omega,fun v hv => ?_⟩
  obtain ⟨e,hE,h'⟩ := s.colors g ((erase_subset v _).trans hu)
    (by rw [card_erase_of_mem hv];omega)
  exact ⟨(mem_sdiff.mp hv).1,(ht.1.extend hE).weaken (by grind) le_rfl⟩

end
end CoverProduct
