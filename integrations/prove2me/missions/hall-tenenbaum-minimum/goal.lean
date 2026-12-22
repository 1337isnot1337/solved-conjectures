import Definitions.Def_Prove2MeHallTenenbaum

open scoped Classical

open Prove2MeHallTenenbaum

theorem Prove2MeHallTenenbaum.upper (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      (∑ n ∈ Finset.Icc 1 x, (blockMin k n hk : ℝ)) ≤
        C * x * Real.log x ^ ((k : ℝ) * ((2 : ℝ) ^ (1 / (k : ℝ)) - 1)) /
          Real.log (Real.log x) ^ (((k : ℝ) - 1) / 2) := by sorry
