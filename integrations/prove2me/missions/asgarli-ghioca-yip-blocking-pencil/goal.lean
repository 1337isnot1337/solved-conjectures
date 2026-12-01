import Definitions.Def_Prove2MeProjectiveBlockingPencil

open Prove2MeProjectiveBlockingPencil

open scoped BigOperators

theorem Prove2MeProjectiveBlockingPencil.logarithmic_order (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ,
      ∀ (K : Type) [Field K] [Fintype K], N ≤ Fintype.card K →
        c * Real.log (Fintype.card K) ≤ (minimumBlocking K d : ℝ) ∧
        (minimumBlocking K d : ℝ) ≤ C * Real.log (Fintype.card K) := by sorry
