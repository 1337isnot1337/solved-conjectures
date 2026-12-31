import WildSixLayout
import Mathlib.Tactic.FinCases

/-! # Check four layouts on each of the 462 permitted maps -/

namespace WildExchange.SixCycles

set_option maxHeartbeats 160000000
set_option maxRecDepth 8192

private def index (i : Fin 14) (r : Fin 33) : Fin 462 :=
  ⟨33*i.val+r.val,by omega⟩

private theorem all_rows (i : Fin 14) :
    ∀ r, correct (matching (index i r)) = true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem checked {m} (h : allowed m) : correct m = true := by
  obtain ⟨n,rfl⟩ := h
  let i : Fin 14 := ⟨n.val/33,by omega⟩
  let r : Fin 33 := ⟨n.val%33,by omega⟩
  have eq : n = index i r := by
    apply Fin.ext
    simp only [i,r,index]
    omega
  rw [eq]
  exact all_rows i r

end WildExchange.SixCycles
