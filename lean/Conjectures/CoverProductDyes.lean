import Conjectures.CoverProductTints

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def Dye (V : Finset α) (E : Finset (Finset α)) (r : ℕ) (a b : α) (X : Finset α) (x : α) :=
  X ⊆ rest V a b ∧ Tint V E r a b (rest V a b \ X) x

theorem Tint.dye (hx : Tint V E r a b X x) : Dye V E r a b (rest V a b \ X) x := by
  have h := hx.1
  exact ⟨sdiff_subset,by rwa [show rest V a b \ (rest V a b \ X) = X by ext;grind]⟩

theorem Apart.dyes (s : Apart V E a b) (g : Bad V E r 1 d 1) :
    Lists (rest V a b) d (Dye V E r a b) := by
  obtain ⟨X,hx⟩ := s.colour g (Or.inl rfl)
  obtain ⟨Y,hy⟩ := s.colour g (Or.inr rfl)
  have hl := s.count
  have hn := g.order
  rw [one_mul] at hn
  have hr := g.large
  refine ⟨?_,?_,_,_,a,b,hx.dye,hy.dye,s.neq⟩
  · rintro T x ⟨ht,hu⟩
    have := card_sdiff_add_card_eq_card ht
    have := hu.2.1
    exact ⟨ht,by omega⟩
  intro T ht hc
  have := card_sdiff_add_card_eq_card ht
  obtain ⟨x,hx⟩ := (s.tints g).total (rest V a b \ T) sdiff_subset (by omega)
  exact ⟨x,ht,hx⟩

theorem Dye.cover (hu : Dye V E r a b X x) (hv : Dye V E r a b Y y)
    (hne : x ≠ y) : Covers (V \ (X ∩ Y)) E 2 := by
  obtain ⟨_,_,_,hx,h1⟩ := hu
  obtain ⟨_,_,_,hy,h2⟩ := hv
  have hc := (single h1 (Subset.refl _)).extend h2
  exact hc.weaken (by unfold rest; grind) le_rfl

theorem rigid_dyes (a b : α) (g : Bad V E r 1 d 1) :
    Rigidity (Dye V E r a b) := by
  intro X Y x y hx hy hd
  by_contra h
  have he : X ∩ Y = ∅ := disjoint_iff_inter_eq_empty.mp hd
  have hc := hx.cover hy h
  rw [he,sdiff_empty] at hc
  exact g.high hc

theorem Apart.first (s : Apart V E a b) (g : Bad V E r 1 d 1) :
    d+1 = r ∧ ∀ v ∈ rest V a b, Loose V E 1 v := by
  have L := s.dyes g
  have R := rigid_dyes a b g
  have hl := L.tight R
  have hc := s.count
  have hn := g.order
  rw [one_mul] at hn
  have := g.small
  refine ⟨by omega,fun v hv => ?_⟩
  obtain ⟨X,Y,x,y,hx,hy,hne,hs⟩ := L.split_at R (by omega) hv
  exact ⟨(rest_mem.mp hv).1,(hx.cover hy hne).weaken (by grind) le_rfl⟩

end
end CoverProduct
