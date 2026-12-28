import Definitions.Def_Prove2MeGriffithsRestricted

open Prove2MeGriffithsRestricted

theorem Prove2MeGriffithsRestricted.range_counterexamples : ∃ δ c : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < c ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∀ j : ℕ,
      (1 / 2 - δ) * n ≤ (j : ℝ) → 2 * j ≤ n →
      ∃ A : Finset ℤ, A.card = n ∧ (∀ a ∈ A, 0 < a) ∧
        c / Real.sqrt n ≤ P A j - P A (j - 1) := by sorry
