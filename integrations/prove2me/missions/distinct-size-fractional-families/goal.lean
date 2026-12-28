import Definitions.Def_Prove2MeFractionalFamilies

open Prove2MeFractionalFamilies

theorem Prove2MeFractionalFamilies.exact_order (θ : ℚ) (hθ : 0 < θ) (h1 : θ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ F : Family n, Sizes F → ClosedTo θ 3 F →
        (F.card : ℝ) ≤ C * Real.sqrt (n * Real.log (Real.log n))) ∧
      ∃ F : Family n, Sizes F ∧ (∀ r : ℕ, ClosedTo θ r F) ∧
        c * Real.sqrt (n * Real.log (Real.log n)) ≤ (F.card : ℝ) := by sorry
