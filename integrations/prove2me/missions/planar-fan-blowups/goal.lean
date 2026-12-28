import Definitions.Def_Prove2MePlanarFan

open Prove2MePlanarFan

theorem Prove2MePlanarFan.super_sqrt (c : ℝ) (hc : 0 < c) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ G : SimpleGraph (Fin n), Planar G ∧
      ∀ b : ℕ, FanCover G b → c * Real.sqrt n < (b : ℝ) := by sorry
