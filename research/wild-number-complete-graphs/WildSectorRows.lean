import WildSectorBasis

/-! # Reducing the first row to a reference row -/

namespace WildExchange.Sectors.Rows
open Cyclic

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000000

private theorem accepted (k : Block) : run empty 13 firstTest k (hints k) ≠ 0 := by
  fin_cases k <;> as_aux_lemma => decide +kernel

theorem reduce {b : Row} (h : Legal empty b) :
    ∃ j r a, ∀ x, acts b j r a x := by
  obtain ⟨w,ok⟩ := sound h _ _ hints accepted
  refine ⟨number w,factor w,centre w,?_⟩
  intro x
  have e := List.all_eq_true.mp ok x (List.mem_finRange _)
  simp only [decide_eq_true_eq] at e
  exact e

end WildExchange.Sectors.Rows
