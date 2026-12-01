import Definitions.Def_Prove2MeFerroniHigashitaniInteriorEhrhart

open Prove2MeFerroniHigashitaniInteriorEhrhart

open scoped BigOperators

theorem Prove2MeFerroniHigashitaniInteriorEhrhart.unbounded_ratio (R : ℝ) (_hR : 0<R) :
    ∃ d : ℕ, ∃ V : Finset (Fin d → ℤ),
      (interior (polytope V)).Nonempty ∧ IDP (polytope V) ∧
      0 < interiorCount (polytope V) 2 ∧
      R < (interiorCount (polytope V) 1 : ℝ)*interiorCount (polytope V) 3 /
        ((interiorCount (polytope V) 2 : ℝ)^2) := by sorry
