import Definitions.Def_Prove2MeApexForestBlowups

open Prove2MeApexForestBlowups

theorem Prove2MeApexForestBlowups.square_root_blowup (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ¬ CliqueMinor G r →
      ∃ (q b : ℕ) (H : SimpleGraph (Fin q)), ApexForest H ∧
        InBlowup G H b ∧ (b : ℝ) ≤ C * Real.sqrt n := by sorry
