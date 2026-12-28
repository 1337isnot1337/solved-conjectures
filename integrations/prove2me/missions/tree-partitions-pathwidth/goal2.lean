import Definitions.Def_Prove2MeTreePartitionWidth

open Prove2MeTreePartitionWidth

theorem Prove2MeTreePartitionWidth.lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ k d : ℕ, 3 ≤ k → 3 ≤ d →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      PathWidthLE G k ∧ G.maxDegree ≤ d ∧
      ∀ (q b : ℕ) (T : SimpleGraph (Fin q)), T.IsTree → InBlowup G T b →
        c * k * d ≤ (b : ℝ) := by sorry
