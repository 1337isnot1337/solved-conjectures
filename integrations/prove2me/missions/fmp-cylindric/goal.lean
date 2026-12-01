import Definitions.Def_Prove2MeFMPCylindricOrderPolynomials

open Prove2MeFMPCylindricOrderPolynomials

open scoped BigOperators

theorem Prove2MeFMPCylindricOrderPolynomials.standard_boundaries (S : Shape) (hS : Standard S) (hA : Acyclic S) :
    ∃ p : Polynomial ℚ, Counts S p ∧ ∀ j : ℕ, 0 ≤ p.coeff j := by sorry
