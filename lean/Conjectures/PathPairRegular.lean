import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

omit [Fintype I] in
def Regular (E : Finset I) (p : I → Z) (b : ℕ) : Prop :=
  ∀ z, (E.filter fun i => p i = z).card = b

omit [Fintype I] in
theorem Regular.count {E : Finset I} {p : I → Z} (h : Regular E p b) (S : Finset Z) :
    (E.filter fun i => p i ∈ S).card = S.card * b := by
  rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl (fun z _ => h z)]
  simp

omit [Fintype I] in
theorem regular_image [Fintype Z] (l : Z → I) {p : I → Z} (h : Bijective (p ∘ l)) :
    Regular (univ.image l) p 1 := by
  intro z
  obtain ⟨a,ha⟩ := h.surjective z
  refine card_eq_one.mpr ⟨l a,?_⟩
  ext i
  rw [mem_singleton, mem_filter]
  constructor
  · rintro ⟨hi,r⟩
    obtain ⟨c,_,rfl⟩ := mem_image.mp hi
    exact congrArg l (h.injective (r.trans ha.symm))
  · rintro rfl
    exact ⟨mem_image_of_mem _ (mem_univ _),ha⟩
end
end PathPair
