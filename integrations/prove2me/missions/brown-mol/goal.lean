import Definitions.Def_Prove2MeBrownMol

open Prove2MeBrownMol

open scoped BigOperators

theorem Prove2MeBrownMol.inner_disk_counterfamily  :
    ∃ N : ℕ, ∀ r ≥ N, ∃ G : SimpleGraph (Fin (5*r+1)),
      G.IsTree ∧ G.diam = 4 ∧
      ∃ z : ℂ, z ≠ 0 ∧ (subtreePolynomial G).IsRoot z ∧ ‖z+(1/2 : ℂ)‖ < 1/2 := by sorry
