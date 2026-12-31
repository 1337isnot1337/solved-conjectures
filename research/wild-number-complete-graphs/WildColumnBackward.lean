import WildColumnTable
import Mathlib.Tactic.FinCases

/-!
# Direct checks of the losses for the backward columns

Each individual kernel reduction ranges over 121 choices,
holding the team, the step and the first coordinate fixed.
-/

namespace WildExchange.Pairs
open Finset Cyclic

set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private theorem backward0 (d : Fin 5) (a : Block) : Agrees .backward 0 d a := by
  fin_cases d <;> fin_cases a <;> as_aux_lemma => decide +kernel

private theorem backward1 (d : Fin 5) (a : Block) : Agrees .backward 1 d a := by
  fin_cases d <;> fin_cases a <;> as_aux_lemma => decide +kernel

private theorem backward2 (d : Fin 5) (a : Block) : Agrees .backward 2 d a := by
  fin_cases d <;> fin_cases a <;> as_aux_lemma => decide +kernel

theorem backward_bounds (j : Layer) : (errors .backward j).card ≤ rate .backward j := by
  apply bound
  fin_cases j
  · exact backward0
  · exact backward1
  · exact backward2

end WildExchange.Pairs
