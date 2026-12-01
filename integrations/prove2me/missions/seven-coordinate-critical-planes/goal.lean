import Definitions.Def_Prove2MeSevenCoordinateCriticalPlane

open Prove2MeSevenCoordinateCriticalPlane

open scoped BigOperators

theorem Prove2MeSevenCoordinateCriticalPlane.all_critical_planes (w z : Fin 7 → ℤ) (_h : Independent w z) :
    planeLoneliness w z=1/7 ↔
      ∃ (e : Equiv.Perm (Fin 7)) (sign : Fin 7 → Bool),
        plane w z=canonical e sign := by sorry
