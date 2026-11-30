import Definitions.Def_Prove2MeAverageDegreeOccupancy

open Prove2MeAverageDegreeOccupancy

open scoped BigOperators

theorem Prove2MeAverageDegreeOccupancy.pointwise {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : TriangleFree G) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    let d := avgDegree G
    (if d = 2 then t * Real.exp (-W (2*t)) / (1 + W (2*t))
     else (W (t*d) - W (2*t)) / (d-2)) ≤ occupancy G t := by sorry
