import WildColumnTable
import Mathlib.Tactic.FinCases

/-!
# Direct checks of the losses for the plain columns

Each individual kernel reduction ranges over 121 choices,
holding the team, the step and the first coordinate fixed.
-/

namespace WildExchange.Pairs
open Finset Cyclic

set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

private theorem plainFirst (j : Layer) (a : Block) : Agrees .plain j 0 a := by
  fin_cases j <;> fin_cases a <;> as_aux_lemma => decide +kernel

theorem plain_bounds (j : Layer) : (errors .plain j).card ≤ rate .plain j := by
  apply bound
  intro d a
  have same : trials d a = (trials 0 a).map (fun t : Trial => (d,t.2)) := by
    simp only [trials,List.map_flatMap,List.map_map,Function.comp_def]
  unfold Agrees cell
  rw [same,List.filter_map,List.length_map]
  exact plainFirst j a

end WildExchange.Pairs
