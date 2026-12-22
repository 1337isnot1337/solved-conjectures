import Conjectures.CompoundTracePorts

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


def perfect (E : I → I → ℝ) := Z E 0 0

theorem perfect_empty (E : I → I → ℝ) : perfect E ∅ ∅ = 1 := by
  simp [perfect,Z,family,sum_filter,show Fits (∅ : Finset I) ∅ ∅ from
    ⟨empty_subset _,by simp,by simp⟩,weight]

theorem perfect_row (E : I → I → ℝ) (hi : i ∈ R) (C : Finset I) :
    perfect E R C = ∑ j ∈ C, E i j * perfect E (R.erase i) (C.erase j) := by
  simpa only [perfect,Pi.zero_apply,zero_mul,zero_add] using expand_row E 0 0 hi C

theorem perfect_col (E : I → I → ℝ) (R : Finset I) (hj : j ∈ C) :
    perfect E R C = ∑ i ∈ R, E i j * perfect E (R.erase i) (C.erase j) := by
  simpa only [perfect,Pi.zero_apply,zero_mul,zero_add] using expand_col E 0 0 R hj

theorem unbalanced (E : I → I → ℝ) (h : R.card ≠ C.card) : perfect E R C = 0 := by
  induction R using Finset.induction_on generalizing C with
  | empty =>
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show C ≠ ∅ from by rintro rfl;exact h rfl)
    rw [perfect_col E _ hj,sum_empty]
  | @insert i R hi ih =>
    rw [perfect_row E (mem_insert_self _ _),erase_insert hi]
    apply sum_eq_zero
    intro j hj
    rw [ih (C:=C.erase j),mul_zero]
    have hc := card_pos.mpr ⟨j,hj⟩
    rw [card_insert_of_notMem hi] at h
    rw [card_erase_of_mem hj]
    omega

theorem perfect_map (d : I ↪ J) {A : J → J → ℝ} (hd : ∀ i j, A (d i) (d j) = E i j)
    (R C : Finset I) : perfect A (R.map d) (C.map d) = perfect E R C := by
  induction R using Finset.induction_on generalizing C with
  | empty =>
    rcases C.eq_empty_or_nonempty with h|⟨j,hj⟩
    · rw [h,map_empty,perfect_empty,perfect_empty]
    rw [map_empty,perfect_col A _ (mem_map_of_mem d hj),perfect_col E _ hj,sum_empty,sum_empty]
  | @insert i R hi ih =>
    rw [map_insert,perfect_row A (mem_insert_self _ _),
      perfect_row E (mem_insert_self _ _),erase_insert hi,erase_insert (by simpa using hi),sum_map]
    apply sum_congr rfl
    intro j _
    rw [hd,← map_erase,ih]

end
end CompoundTrace
