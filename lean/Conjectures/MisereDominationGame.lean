import Conjectures.MisereDominationGame.Cycle

/-! # Misère domination game on paths and cycles

The game (`MisereDominationGame.MoverWins`) is played on a finite simple graph: players
alternately choose a vertex whose closed neighbourhood contains a still-undominated vertex,
and the player who makes the last move loses. `MoverWins G Finset.univ` says the first player
wins from the start position (all vertices undominated).

This file collects the main theorems: the complete winner classification on every path
`pathGraph n` (`n ≥ 1`) and every cycle `cycleGraph n` (`n ≥ 3`). -/

namespace MisereDominationGame

open SimpleGraph

/-- The first player wins the misère domination game on `G`. -/
abbrev FirstPlayerWins {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  MoverWins G Finset.univ

/-- On the path of order `n ≥ 1`, the second player wins exactly when `n = 1`, `n = 5`
or `n ≡ 2 (mod 4)`. -/
theorem path_secondPlayerWins_iff (n : ℕ) (hn : 1 ≤ n) :
    ¬ FirstPlayerWins (pathGraph n) ↔ (n = 1 ∨ n = 5 ∨ n % 4 = 2) := by
  rw [FirstPlayerWins, path_firstPlayerWins_iff n hn, not_not]

/-- On the cycle of order `n ≥ 3`, the first player wins exactly when `n = 4`, `n = 8`
or `n ≥ 13` with `n ≡ 1 (mod 4)`. -/
theorem cycle_firstPlayerWins_iff' (n : ℕ) (hn : 3 ≤ n) :
    FirstPlayerWins (cycleGraph n) ↔ (n = 4 ∨ n = 8 ∨ (13 ≤ n ∧ n % 4 = 1)) :=
  cycle_firstPlayerWins_iff n hn

/-- **Main theorem** (paths and cycles). -/
theorem misere_domination_paths_and_cycles :
    (∀ n, 1 ≤ n → (¬ FirstPlayerWins (pathGraph n) ↔ (n = 1 ∨ n = 5 ∨ n % 4 = 2))) ∧
    (∀ n, 3 ≤ n → (FirstPlayerWins (cycleGraph n) ↔ (n = 4 ∨ n = 8 ∨ (13 ≤ n ∧ n % 4 = 1)))) :=
  ⟨path_secondPlayerWins_iff, cycle_firstPlayerWins_iff'⟩

end MisereDominationGame

#print axioms MisereDominationGame.misere_domination_paths_and_cycles
#print axioms MisereDominationGame.path_state
