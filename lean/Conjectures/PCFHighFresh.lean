import Conjectures.PCFHighPalette

/-! Complete the intermediate-size neighborhoods. Until there are enough
singletons, the extra choices use fresh colors. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {f : V → Option C} {x : V} {c : C} {h : ℕ}

theorem fresh_subset (fresh : x ∈ S → some c ∉ palette f S) :
    nonsingles (addColor f x c) S ⊆ nonsingles f S := by
  intro i hi
  obtain ⟨is,col,j,js,eq,ne⟩ := repeated.mp hi
  have not_new (a b : V) (ha : a ∈ S) (hb : b ∈ S) (nab : b ≠ a)
      (same : addColor f x c b = addColor f x c a) : a ≠ x := by
    intro e
    subst a
    rw [add_self,add_other nab] at same
    exact fresh ha (mem_erase.mpr ⟨by simp,mem_image.mpr ⟨b,hb,same⟩⟩)
  have ix := not_new i j is js ne eq
  have jx := not_new j i js is ne.symm eq.symm
  rw [add_other ix] at col
  rw [add_other ix,add_other jx] at eq
  exact repeated.mpr ⟨is,col,j,js,eq,ne⟩

def Adequate (h : ℕ) (S : Finset V) (f : V → Option C) : Prop :=
  h ≤ (singles f S).card ∨ (nonsingles f S).card ≤ 2

theorem Adequate.protect (ok : Adequate h S f) : Protects f S h (Adequate h S) := by
  by_cases enough : h ≤ (singles f S).card
  · obtain ⟨D,hd,hd'⟩ := protect_singletons enough
    exact ⟨D,hd,fun i a hi ha => Or.inl (hd' i a hi ha)⟩
  have small := ok.resolve_left enough
  exact ⟨palette f S,(small_palette small).trans (by omega),
    fun _ _ _ free => Or.inr ((card_le_card (fresh_subset free)).trans small)⟩

theorem Adequate.finish (ok : Adequate h S f) (size : h+2 ≤ S.card) (full : ∀ x, f x ≠ none) :
    h ≤ (singles f S).card := by
  rcases ok with h|h
  · exact h
  have empty : holes f S = ∅ := by ext; simp [holes,full]
  rw [nonsingles,empty,empty_union,card_sdiff_of_subset (show singles f S ⊆ S from filter_subset _ _)] at h
  omega

end PCF
