import Definitions.Def_Prove2MePlanarSubtraction

open Prove2MePlanarSubtraction

open scoped BigOperators

theorem Prove2MePlanarSubtraction.both_nonsemilinear :
    ¬ Semilinear {p : ℕ×ℕ | Wins p.1 p.2} ∧
    ¬ Semilinear {p : ℕ×ℕ | ¬ Wins p.1 p.2} := by sorry
