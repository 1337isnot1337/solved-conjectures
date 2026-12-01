import Definitions.Def_Prove2MeFerroniHigashitaniInteriorEhrhart

open Prove2MeFerroniHigashitaniInteriorEhrhart

open scoped BigOperators

theorem Prove2MeFerroniHigashitaniInteriorEhrhart.dimension_170 :
    ∃ V : Finset (Fin 170 → ℤ),
      (interior (polytope V)).Nonempty ∧ IDP (polytope V) ∧
      (interiorCount (polytope V) 2)^2 <
        interiorCount (polytope V) 1 * interiorCount (polytope V) 3 := by sorry
