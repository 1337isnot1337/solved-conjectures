import Definitions.Def_Prove2MeZeroSector

open Prove2MeZeroSector

open scoped BigOperators

theorem Prove2MeZeroSector.question_false  :
    ¬ ∀ α p : ℝ, 0 < α → 0 < p → (reduces (diagonal α p) ↔ 2 ≤ p) := by sorry
