import Definitions.Def_Prove2MeErdosVertexCriticalOrientations

open Prove2MeErdosVertexCriticalOrientations

theorem Prove2MeErdosVertexCriticalOrientations.uniform_deletion :
    (∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k e r : ℕ, k₀ ≤ k → r ∈ deletionCounts e k →
      ((k : ℝ) - 1) * Real.sqrt (2 * (e : ℝ)) +
        c * (k : ℝ)^2 * (Real.log k / Real.log 2) ≤ (e : ℝ) - (r : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 3 ≤ k₀ ∧ ∀ k e : ℕ, k₀ ≤ k →
      (2 + ε) * (k : ℝ)^2 * (Real.log k / Real.log 2)^2 ≤ (e : ℝ) →
      ∃ r : ℕ, IsGreatest (deletionCounts e k) r ∧
        (e : ℝ) - (r : ℝ) ≤
          (2 * (k : ℝ) - 3) * Real.sqrt (2 * ((k : ℝ) - 1) * e / ((k : ℝ) - 2)) +
            (2 + ε) * (k : ℝ)^2 * (Real.log k / Real.log 2)^2) := by sorry
