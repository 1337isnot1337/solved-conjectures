import Definitions.Def_Prove2MeTableauLogConcave

open scoped Classical
open Filter Topology

open Prove2MeTableauLogConcave

theorem Prove2MeTableauLogConcave.two_sided :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-C * Real.sqrt n) ≤ rate n ∧ rate n ≤ Real.exp (-c * Real.sqrt n) := by sorry
