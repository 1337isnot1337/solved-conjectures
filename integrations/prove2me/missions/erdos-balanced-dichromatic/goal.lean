import Definitions.Def_Prove2MeErdosVertexCriticalOrientations

open Prove2MeErdosVertexCriticalOrientations

theorem Prove2MeErdosVertexCriticalOrientations.balanced :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 16 ≤ k₀ ∧
      ∀ (k : ℕ), k₀ ≤ k → ∀ (K : SimpleGraph (Fin k × Fin k)),
        (∀ u v, K.Adj u v ↔ u.1 ≠ v.1) →
        VertexCritical K k ∧
        (∀ J : SimpleGraph (Fin k × Fin k), J ≤ K → HasDichromaticNumber J k →
          (Nat.choose k 2 : ℝ) * (k : ℝ) * (Real.log k / Real.log 2) ≤
            (J.edgeSet.ncard : ℝ)) ∧
        (∃ J : SimpleGraph (Fin k × Fin k), J ≤ K ∧ HasDichromaticNumber J k ∧
          (J.edgeSet.ncard : ℝ) ≤ C * (k : ℝ)^3 * (Real.log k)^2 / Real.log (Real.log k)) := by sorry
