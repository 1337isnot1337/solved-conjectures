import Definitions.Def_Prove2MeSevenCoordinateCriticalPlane

open Prove2MeSevenCoordinateCriticalPlane

open scoped BigOperators

theorem Prove2MeSevenCoordinateCriticalPlane.large_speed_consequence (D : List ℕ) (_hD : Primitive 7 D)
    (_hnorm : 7*(42:ℝ)^10 ≤ Real.sqrt (∑ d ∈ D.toFinset, (d : ℝ)^2))
    (_hnear : NearTight 7 D) :
    ∃ s : ℕ, 0<s ∧ D.Perm (cliqueFamily 7 s) ∧
      loneliness D=(s : ℝ)/(7*(s : ℝ)+1) := by sorry
