import Definitions.Def_Prove2MeErdosContinuumLemniscateArea

open Prove2MeErdosContinuumLemniscateArea

theorem Prove2MeErdosContinuumLemniscateArea.quadratic_area_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ c : ℝ, 0 < c → c < 1 →
      (∀ K : Set ℂ, IsContinuumOfCapacity K (1 - c) →
        ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, z i ∈ K) →
          ENNReal.ofReal (a * c ^ 2) ≤ lemniscateArea z) ∧
      IsContinuumOfCapacity (centeredSegment c) (1 - c) ∧
      ∃ n : ℕ, 0 < n ∧ ∃ z : Fin n → ℂ, (∀ i, z i ∈ centeredSegment c) ∧
        lemniscateArea z ≤ ENNReal.ofReal (b * c ^ 2) := by sorry
