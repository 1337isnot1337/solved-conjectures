import Definitions.Def_Prove2MeRosenGreedy

open Prove2MeRosenGreedy

theorem Prove2MeRosenGreedy.five_fourths (a : ℕ → ℕ) (h : Greedy a) (n : ℕ) :
    n ≤ pairs a n n ∧ 4 * pairs a n n ≤ 5*n := by sorry
