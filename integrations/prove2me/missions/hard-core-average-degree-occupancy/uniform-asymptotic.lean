import Definitions.Def_Prove2MeAverageDegreeOccupancy

open Prove2MeAverageDegreeOccupancy

open scoped BigOperators

theorem Prove2MeAverageDegreeOccupancy.uniform_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (t : ℝ),
      TriangleFree G → 0 < t → t ≤ 1 → M ≤ t*avgDegree G →
      (1-ε) * Real.log (t*avgDegree G) / avgDegree G ≤ occupancy G t := by sorry
