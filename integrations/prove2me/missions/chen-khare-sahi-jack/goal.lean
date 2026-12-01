import Definitions.Def_Prove2MeCKSJack

open Prove2MeCKSJack

open scoped BigOperators

theorem Prove2MeCKSJack.all_ranks_and_parameters (n : ℕ) (_hn : 5 ≤ n) (τ : ℝ) (_hτ₀ : 1<τ) (_hτ₁ : τ<2) :
    ∃ F : FunctionFamily n, HallFamily n 5 (jackWeight τ) F ∧ Outside F := by sorry
