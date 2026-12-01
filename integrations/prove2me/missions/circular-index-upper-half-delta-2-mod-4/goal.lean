import Definitions.Def_Prove2MeCircularUpperHalfTwoResidues

open Prove2MeCircularUpperHalfTwoResidues

open scoped BigOperators

theorem Prove2MeCircularUpperHalfTwoResidues.insertion_families :
    (∀ g : ℕ, 7 ≤ g → ExistsWithIndex (6*g+1) (4*g+2) (4*(g : ℝ)+2+2/3)) ∧
    (∀ g : ℕ, 6 ≤ g → ExistsWithIndex (6*g+1) (4*g+1) (4*(g : ℝ)+1+2/3)) := by sorry
