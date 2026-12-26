import Definitions.Def_Prove2MeErdosVertexCriticalOrientations

open Prove2MeErdosVertexCriticalOrientations

theorem Prove2MeErdosVertexCriticalOrientations.extremal_deletion :
    (∀ (k e r : ℕ), 2 ≤ k → r ∈ deletionCounts e k →
      ((k : ℝ) - 1) * Real.sqrt (2 * (e : ℝ)) ≤ (e : ℝ) - (r : ℝ)) ∧
    (∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ e₀ : ℕ,
      ∀ e : ℕ, e₀ ≤ e → ∃ f : ℕ, IsGreatest (deletionCounts e k) f ∧
        (e : ℝ) - (f : ℝ) ≤ C * Real.sqrt (e : ℝ)) ∧
    (∀ e : ℕ, 3 ≤ e → IsGreatest (deletionCounts e 2) 0) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), VertexCritical G 1 ↔ n = 1) := by sorry
