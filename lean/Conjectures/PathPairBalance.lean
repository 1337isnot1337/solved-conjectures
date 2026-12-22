import Conjectures.PathPairCapacity

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

omit [Fintype I] in
theorem pair_slots (L R : I → X) (hl : Injective L) (hr : Injective R)
    (apart : ∀ i j, L i ≠ R j) :
    ∃ π : Equiv.Perm X, ∀ i, π (L i) = R i := by
  let swap (x : X) := if h : ∃ i, L i = x then R h.choose
      else if k : ∃ j, R j = x then L k.choose else x
  have a (i : I) : swap (L i) = R i := by
    have h : ∃ j, L j = L i := ⟨i,rfl⟩
    exact (dite_eq_left h).trans (congrArg R (hl h.choose_spec))
  have b (i : I) : swap (R i) = L i := by
    have h : ¬ ∃ j, L j = R i := fun ⟨j,h⟩ => apart j i h
    have k : ∃ j, R j = R i := ⟨i,rfl⟩
    unfold swap
    rw [dite_eq_right h, dite_eq_left k, hr k.choose_spec]
  have inv (x : X) : swap (swap x) = x := by
    by_cases h : ∃ i, L i = x
    · obtain ⟨i,rfl⟩ := h
      rw [a,b]
    by_cases k : ∃ i, R i = x
    · obtain ⟨i,rfl⟩ := k
      rw [b,a]
    have e : swap x = x := by unfold swap; rw [dite_eq_right h, dite_eq_right k]
    rw [e,e]
  exact ⟨⟨swap,swap,inv,inv⟩,a⟩
end
end PathPair
