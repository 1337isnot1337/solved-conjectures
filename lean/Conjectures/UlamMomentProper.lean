import Conjectures.UlamMomentPattern

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {r : ℕ}

def slots (a : Fin r → Option (Fin r)) :=
  (univ.filter fun j => (a j).isSome = true).card

def fresh (a : Fin r → Option (Fin r)) := univ.filter fun j => a j = none

theorem slots_add (a : Fin r → Option (Fin r)) :
    slots a + (fresh a).card = r := by
  have h : fresh a = univ.filter (fun j => ¬ (a j).isSome = true) := by
    ext j; simp [fresh]
  rw [h,slots,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem points_eq (p : Pattern r) :
    points p = slots (fun j => (p j).1) + slots (fun j => (p j).2) := by
  unfold points copies singles crosses slots
  simp only [card_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  unfold copied single crossed
  rcases h : p j with ⟨_|i,_|k⟩
  · simp
  · simp
  · simp
  by_cases e : i = k
  · subst k
    simp
  simp [e,Ne.symm e]

theorem proper_left {p : Pattern r} (h : Proper p) {a b : Fin r}
    (same : (p a).1 = (p b).1) (used : (p a).1 ≠ none) : a = b := by
  cases ha : (p a).1 with
  | none => exact False.elim (used ha)
  | some i => exact h.1 a b i ha (same.symm.trans ha)

theorem proper_right {p : Pattern r} (h : Proper p) {a b : Fin r}
    (same : (p a).2 = (p b).2) (used : (p a).2 ≠ none) : a = b := by
  cases ha : (p a).2 with
  | none => exact False.elim (used ha)
  | some i => exact h.2 a b i ha (same.symm.trans ha)

end
end Ulam.Moment
