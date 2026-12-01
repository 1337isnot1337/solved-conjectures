import Definitions.Def_Prove2MeGreedyFourier

open Prove2MeGreedyFourier

open scoped BigOperators

theorem Prove2MeGreedyFourier.quadratic_log_limsup (x : ℕ → ℝ) (hx : Greedy x) :
    Filter.limsup (fun n : ℕ => weightedSum x n / (Real.log (n : ℝ))^2)
      Filter.atTop = 1/(6*Real.log 2) := by sorry
