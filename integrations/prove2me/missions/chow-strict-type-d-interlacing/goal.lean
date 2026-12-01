import Definitions.Def_Prove2MeChowStrictTypeD

open Prove2MeChowStrictTypeD

open scoped BigOperators

theorem Prove2MeChowStrictTypeD.strict_interlacing (n : ℕ) (_hn : 3 ≤ n) :
    ∃ u : Fin n → ℝ, ∃ v : Fin (n+1) → ℝ,
      StrictMono u ∧ StrictMono v ∧
      (∀ i, (eulerian n).IsRoot (u i)) ∧
      (∀ j, (eulerian (n+1)).IsRoot (v j)) ∧
      ∀ i, v i.castSucc<u i ∧ u i<v i.succ := by sorry
