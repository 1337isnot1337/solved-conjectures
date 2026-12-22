import Conjectures.FourierIterBasic

namespace FourierDim.Iter
open Finset
open scoped Classical

theorem image_loss {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    {K T : Finset X} (sub : K ⊆ T) :
    (K.card:ℝ) - (K.image f).card ≤ (T.card:ℝ) - (T.image f).card := by
  have cover : T.image f ⊆ K.image f ∪ (T \ K).image f := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases h : x ∈ K
    · exact mem_union_left _ (mem_image_of_mem f h)
    · exact mem_union_right _ (mem_image_of_mem f (mem_sdiff.mpr ⟨hx,h⟩))
  have count := (card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [card_sdiff_of_subset sub] at count
  have le := card_le_card sub
  have e : (K.card:ℝ) + (T.image f).card ≤ (T.card:ℝ) + (K.image f).card := by
    exact_mod_cast (show K.card + (T.image f).card ≤ T.card + (K.image f).card by omega)
  linarith

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- Identifications on one possible answer give at least as many
identifications in the quotient of the entire original support. -/
theorem class_loss {S : Finset G} {A : Submodule (ZMod 2) G} {K : Finset (G ⧸ A)}
    (sub : K ⊆ S.image A.mkQ) (D : Submodule (ZMod 2) (G ⧸ A)) :
    (K.card:ℝ) - (K.image D.mkQ).card ≤
      (classes S A:ℝ) - classes S (lift A D) := by
  rw [classes_lift]
  exact image_loss D.mkQ sub

end FourierDim.Iter
