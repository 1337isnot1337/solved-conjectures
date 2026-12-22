import Definitions.Def_Prove2MeGrekosConstruction

open Prove2MeGrekosConstruction

theorem Prove2MeGrekosConstruction.infinitely_many_deletions :
    ∃ A : Set ℕ, covers 3 A ∧ {b : ℕ | b ∈ A ∧ ¬ covers 4 (A \ {b})}.Infinite := by sorry
