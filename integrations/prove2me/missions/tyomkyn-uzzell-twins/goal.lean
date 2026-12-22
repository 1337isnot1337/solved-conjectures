import Definitions.Def_Prove2MeTwinDeficit

open Prove2MeTwinDeficit

theorem Prove2MeTwinDeficit.sharp_deficit (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      (∀ G : SimpleGraph (Fin n), eligible r G →
        cost r n - C * n ≤ deficit r G) ∧
      ∃ G : SimpleGraph (Fin n), eligible r G ∧ deficit r G ≤ cost r n + C * n := by sorry
