import Conjectures.PCFCompleteSteps
import Mathlib.Tactic.Linarith

/-! Singleton survival under arbitrary extensions. Each lost singleton
must have its original color taken by at least one hole. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {f g : V → Option C} {S : Finset V} {x y : V} {c : C}

lemma single_mem : x ∈ singles f S ↔
    x ∈ S ∧ f x ≠ none ∧ ∀ y ∈ S, f y = f x → y = x := mem_filter

lemma single_survives (hx : f x = none) (hy : y ∈ singles f S)
    (safe : x ∈ S → some c ≠ f y) : y ∈ singles (addColor f x c) S := by
  obtain ⟨ys,p,u⟩ := single_mem.mp hy
  have ny : y ≠ x := fun e => p (e ▸ hx)
  rw [single_mem, add_other ny]
  refine ⟨ys,p,fun z zs eq => ?_⟩
  by_cases h : z = x
  · subst z
    exact (safe zs (by simpa using eq)).elim
  rw [add_other h] at eq
  exact u _ zs eq

lemma fresh_single (xs : x ∈ S) (free : some c ∉ palette f S) :
    x ∈ singles (addColor f x c) S := by
  rw [single_mem,add_self]
  refine ⟨xs,by simp,fun y ys e => ?_⟩
  by_contra ne
  rw [add_other ne] at e
  exact free (mem_erase.mpr ⟨by simp,mem_image.mpr ⟨y,ys,e⟩⟩)

lemma Keeps.budget (k : Keeps f g) (S : Finset V) :
    (singles f S).card ≤ (singles g S).card + (holes f S).card := by
  have loss : (singles f S \ singles g S).card ≤ ((holes f S).image g).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      obtain ⟨is,p,u⟩ := single_mem.mp a
      by_contra hn
      apply b
      rw [single_mem,k i p]
      refine ⟨is,p,fun j js eq => ?_⟩
      by_cases hj : f j = none
      · exact (hn (mem_image.mpr ⟨j, mem_filter.mpr ⟨js,hj⟩, eq⟩)).elim
      rw [k _ hj] at eq
      exact u _ js eq
    · intro i hi j hj e
      exact (single_mem.mp (mem_sdiff.mp hj).1).2.2 i
        (single_mem.mp (mem_sdiff.mp hi).1).1 e
  have sub : singles f S ⊆ singles g S ∪ (singles f S \ singles g S) := by
    intro i hi
    by_cases h : i ∈ singles g S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (loss.trans card_image_le) _))

theorem Keeps.test (k : Keeps f g) {γ : ℝ}
    (h : ((holes f S).card:ℝ) + γ*S.card ≤ (singles f S).card) :
    γ*S.card ≤ ((singles g S).card:ℝ) := by
  have e : ((singles f S).card:ℝ) ≤ (singles g S).card + (holes f S).card := by
    exact_mod_cast k.budget S
  linarith

end PCF
