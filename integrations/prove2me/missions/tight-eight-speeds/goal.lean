import Definitions.Def_Prove2MeEightSpeedTightness

open Prove2MeEightSpeedTightness

open scoped BigOperators

theorem Prove2MeEightSpeedTightness.all_dilations (v : Fin 8 → ℕ) (hv : Speeds v) :
    (loneliness v ≤ 1/9 ↔ Dilated v) ∧ (Dilated v → loneliness v=1/9) := by sorry
