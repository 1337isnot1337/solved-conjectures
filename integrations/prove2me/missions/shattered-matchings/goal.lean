import Definitions.Def_Prove2MeShatteredSystems

open Prove2MeShatteredSystems

theorem Prove2MeShatteredSystems.two_sided_bound (r : ℕ) (hr : 2 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (∀ F : Family n, MaximalMeeting F →
      ∃ M : Family n, Blocks r M ∧ Shatters F M ∧ n / (2*r-1) ≤ M.card) ∧
    ∃ F : Family n, MaximalMeeting F ∧ ∀ M : Family n, Blocks r M → Shatters F M →
      (M.card : ℝ) ≤ (n : ℝ) / (2 * (r : ℝ) - 1) +
        C * n * (Real.log n / n) ^ (((r : ℝ) - 1) / (2 * (2 * r - 1 : ℝ))) := by sorry
