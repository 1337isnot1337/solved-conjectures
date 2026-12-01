import Definitions.Def_Prove2MeNineSpeedTightness

open Prove2MeNineSpeedTightness

open scoped BigOperators

theorem Prove2MeNineSpeedTightness.primitive_equality (v : Fin 9 → ℕ) (hv : Speeds v) (hp : Primitive v) :
    (loneliness v ≤ 1/10 ↔ Consecutive v) ∧ (Consecutive v → loneliness v=1/10) := by sorry
