import Definitions.Def_Prove2MeStarEdgeMatchingThreshold

open Prove2MeStarEdgeMatchingThreshold

theorem Prove2MeStarEdgeMatchingThreshold.exact_threshold :
    (∀ t : ℕ, 0 < t →
      IsGreatest (fractions AColoring t) (optimum t) ∧
      IsGreatest (fractions CColoring t) (optimum t) ∧
      optimum t ∈ fractions SquareFreeStar t) ∧
    IsGreatest (unboundedFractions AColoring) (2 / 3) ∧
    IsGreatest (unboundedFractions CColoring) (2 / 3) := by sorry
