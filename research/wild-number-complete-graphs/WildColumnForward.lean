import WildColumnTable
import Mathlib.Tactic.FinCases

/-!
# Direct checks of the losses for the forward columns

Each individual kernel reduction ranges over 121 choices,
holding the team, the step and the first coordinate fixed.
-/

namespace WildExchange.Pairs
open Finset Cyclic

set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private theorem forward0 (d : Fin 5) (a : Block) : Agrees .forward 0 d a := by
  fin_cases d <;> fin_cases a <;> as_aux_lemma => decide +kernel

private theorem forward1 (d : Fin 5) (a : Block) : Agrees .forward 1 d a := by
  fin_cases d <;> fin_cases a <;> as_aux_lemma => decide +kernel

private theorem forward2 (d : Fin 5) (a : Block) : Agrees .forward 2 d a := by
  fin_cases d <;> fin_cases a <;> as_aux_lemma => decide +kernel

theorem forward_bounds (j : Layer) : (errors .forward j).card ≤ rate .forward j := by
  apply bound
  fin_cases j
  · exact forward0
  · exact forward1
  · exact forward2

end WildExchange.Pairs
