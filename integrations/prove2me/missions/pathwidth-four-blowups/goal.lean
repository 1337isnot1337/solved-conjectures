import Definitions.Def_Prove2MePathwidthFourBlowups

open Prove2MePathwidthFourBlowups

theorem Prove2MePathwidthFourBlowups.square_root_blowup (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ¬ CliqueMinor G r →
      ∃ (q b : ℕ) (H : SimpleGraph (Fin q)), PathWidthLE H 4 ∧
        InBlowup G H b ∧ (b : ℝ) ≤ C * Real.sqrt n := by sorry
