import WildThirdData
import Mathlib.Tactic.FinCases

/-! # Check all single-colour bounds from the cost formula -/

namespace WildExchange.Teams.Third

set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private def slice (x : Fin 6) (y : Fin 36) := 36*x.val + y.val
private def Accurate (x : Fin 6) : Prop :=
  ∀ i : Fin 36, feasible (slice x i) = true → ∀ a : Fin 39,
    value (slice x i) a.val = table (slice x i) a.val

private theorem home0 : Accurate 0 := by
  intro i
  fin_cases i <;> unfold slice <;> as_aux_lemma => decide +kernel

private theorem home1 : Accurate 1 := by
  intro i
  fin_cases i <;> unfold slice <;> as_aux_lemma => decide +kernel

private theorem home2 : Accurate 2 := by
  intro i
  fin_cases i <;> unfold slice <;> as_aux_lemma => decide +kernel

private theorem home3 : Accurate 3 := by
  intro i
  fin_cases i <;> unfold slice <;> as_aux_lemma => decide +kernel

private theorem home4 : Accurate 4 := by
  intro i
  fin_cases i <;> unfold slice <;> as_aux_lemma => decide +kernel

private theorem home5 : Accurate 5 := by
  intro i
  fin_cases i <;> unfold slice <;> as_aux_lemma => decide +kernel

theorem entries {n a : ℕ} (small : n < 216) (limit : a < 39) (good : feasible n = true) :
    value n a = table n a := by
  have each : ∀ x, Accurate x := by
    intro x
    fin_cases x
    · exact home0
    · exact home1
    · exact home2
    · exact home3
    · exact home4
    · exact home5
  let x : Fin 6 := ⟨n/36,by omega⟩
  let i : Fin 36 := ⟨n%36,by omega⟩
  have eq : slice x i = n := by unfold slice; dsimp [x,i]; omega
  have t := each x i (eq.symm ▸ good) ⟨a,limit⟩
  rw [eq] at t
  exact t

end WildExchange.Teams.Third
