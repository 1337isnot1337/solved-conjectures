import WildThirdPlans
import Mathlib.Tactic.FinCases

/-! # Both orders of the teams, at every compatible triple of diagonals -/

namespace WildExchange.Teams.Third

set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private def chunk (i : Fin 6) :=
  ∀ j : Fin 36, ∀ y : Fin 216, check (36*i.val+j.val) y.val = true

private theorem run0 : chunk 0 := by
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel

private theorem run1 : chunk 1 := by
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel

private theorem run2 : chunk 2 := by
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel

private theorem run3 : chunk 3 := by
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel

private theorem run4 : chunk 4 := by
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel

private theorem run5 : chunk 5 := by
  intro j
  fin_cases j <;> as_aux_lemma => decide +kernel

theorem joint (x y : Fin 216) : check x.val y.val = true := by
  have h : ∀ i, chunk i := by
    intro i
    fin_cases i
    · exact run0
    · exact run1
    · exact run2
    · exact run3
    · exact run4
    · exact run5
  have a := h ⟨x.val/36,by omega⟩ ⟨x.val%36,by omega⟩ y
  change check (36 * (x.val/36) + x.val%36) _ = true at a
  rwa [Nat.div_add_mod] at a

end WildExchange.Teams.Third
