import Definitions.Def_Prove2MeFMPCylindricOrderPolynomials

open Prove2MeFMPCylindricOrderPolynomials

open scoped BigOperators

theorem Prove2MeFMPCylindricOrderPolynomials.relaxed_seam_counterexample :
    Relaxed exampleShape ∧ Acyclic exampleShape ∧ Fintype.card (Cell exampleShape)=13 ∧
    ∃ p : Polynomial ℚ, Counts exampleShape p ∧ p.coeff 1=-(1 : ℚ)/17160 := by sorry
