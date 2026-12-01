import Definitions.Def_Prove2MeElevenThroughFourteenTightness

open Prove2MeElevenThroughFourteenTightness

open scoped BigOperators

theorem Prove2MeElevenThroughFourteenTightness.exact_classification (k : ℕ) (hl : 10 ≤ k) (hu : k ≤ 13) (v : Fin k → ℕ)
    (hv : Speeds v) (hp : Primitive v) :
    (loneliness v ≤ 1/((k : ℝ)+1) ↔ Listed v) ∧
    (Listed v → loneliness v=1/((k : ℝ)+1)) := by sorry
