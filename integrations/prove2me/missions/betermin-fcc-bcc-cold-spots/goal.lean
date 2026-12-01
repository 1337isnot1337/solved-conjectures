import Definitions.Def_Prove2MeCheckerboardColdSpots

open Prove2MeCheckerboardColdSpots

open scoped BigOperators

theorem Prove2MeCheckerboardColdSpots.universal_cold_spots (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a)
    (z : Coordinates n) :
    (ColdSpot (checkerboard n) a z ↔ DeepHole (checkerboard n) z) ∧
    (ColdSpot (dualCheckerboard n) a z ↔ DeepHole (dualCheckerboard n) z) := by sorry
