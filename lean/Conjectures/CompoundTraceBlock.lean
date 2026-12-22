import Conjectures.CompoundTracePerfect

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


def block (E : I → I → ℝ) (A : J → J → ℝ) : I ⊕ J → I ⊕ J → ℝ
  | .inl i, .inl j => E i j
  | .inr i, .inr j => A i j
  | _,_ => 0

omit [DecidableEq I] [DecidableEq J] in
theorem block_pos {A : J → J → ℝ} (hE : Positive E) (hA : Positive A) :
    Positive (block E A) := by
  rintro (i|i) (j|j)
  · exact hE i j
  · exact le_rfl
  · exact le_rfl
  exact hA i j

theorem drop_left (R : Finset I) (S : Finset J) (i : I) :
    (R.disjSum S).erase (.inl i) = (R.erase i).disjSum S := by
  ext (a|b) <;> simp

theorem block_empty (E : I → I → ℝ) (A : J → J → ℝ) (S T : Finset J)
    (h : C.Nonempty) : perfect (block E A) (Finset.disjSum (∅ : Finset I) S) (C.disjSum T) = 0 := by
  obtain ⟨j,hj⟩ := h
  rw [perfect_col _ _ (inl_mem_disjSum.mpr hj),sum_disjSum]
  simp [block]

theorem block_prod (E : I → I → ℝ) (A : J → J → ℝ) (R C : Finset I) (S T : Finset J) :
    perfect (block E A) (R.disjSum S) (C.disjSum T) = perfect E R C * perfect A S T := by
  induction R using Finset.induction_on generalizing C with
  | empty =>
    rcases C.eq_empty_or_nonempty with h|h
    · rw [h,perfect_empty,one_mul,empty_disjSum,empty_disjSum]
      exact perfect_map _ (fun _ _ => rfl) _ _
    obtain ⟨j,hj⟩ := h
    rw [block_empty E A S T (C:=C) ⟨j,hj⟩,perfect_col E _ hj,sum_empty,zero_mul]
  | @insert i R hi ih =>
    rw [perfect_row _ (inl_mem_disjSum.mpr (mem_insert_self i R)),
      perfect_row E (mem_insert_self i R),drop_left,erase_insert hi,sum_disjSum,sum_mul]
    simp only [block,zero_mul,sum_const_zero,add_zero,drop_left,ih,mul_assoc]

end
end CompoundTrace
