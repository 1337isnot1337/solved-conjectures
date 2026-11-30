import Definitions.Def_Prove2MeProjectiveRigidity

open Prove2MeProjectiveRigidity

open scoped BigOperators

theorem Prove2MeProjectiveRigidity.projective_equivalence (μ ν : MeasureTheory.Measure Point)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hμ : LineNull μ) (hν : LineNull ν)
    (horder : ∀ n, orientationLaw μ n = orientationLaw ν n)
    (hdim : 1 < dimH (support μ)) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
      μ {p | (A.mulVec (liftPoint p)) 2 = 0} = 0 ∧
      MeasureTheory.Measure.map (project A) μ = ν := by sorry
