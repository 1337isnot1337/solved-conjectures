import Definitions.Def_Prove2MeLowerOrientedGeneralPositionComplexity

open Prove2MeLowerOrientedGeneralPositionComplexity

open scoped BigOperators

theorem Prove2MeLowerOrientedGeneralPositionComplexity.two_leaf_equivalence {n : ℕ} (G : SimpleGraph (Fin n))
    (h : Set.ncard {v | degree G v=1}=2) :
    CanOrientTwo G ↔ HamiltonPath G := by sorry
