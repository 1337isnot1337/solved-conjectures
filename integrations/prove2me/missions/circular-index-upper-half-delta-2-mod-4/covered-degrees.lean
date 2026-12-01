import Definitions.Def_Prove2MeCircularUpperHalfTwoResidues

open Prove2MeCircularUpperHalfTwoResidues

open scoped BigOperators

theorem Prove2MeCircularUpperHalfTwoResidues.covered_degrees :
    (∀ d : ℕ, 8 ≤ d → Even d → UpperHalf d) ∧
    (∀ d : ℕ, 21 ≤ d → d%4=1 → UpperHalf d) := by sorry
