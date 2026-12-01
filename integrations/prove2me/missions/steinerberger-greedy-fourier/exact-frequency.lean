import Definitions.Def_Prove2MeGreedyFourier

open Prove2MeGreedyFourier

open scoped BigOperators

theorem Prove2MeGreedyFourier.exact_frequency (x : ℕ → ℝ) (hx : Greedy x) (n l : ℕ) (hl : 0 < l) :
    let d := (2 : ℝ)^(padicValNat 2 l+1)
    ‖fourierSum x n l‖ = d * distToInteger ((n : ℝ)/d) := by sorry
