import Definitions.Def_Prove2MeErdosHajnalVectorColoring

open Prove2MeErdosHajnalVectorColoring

open scoped BigOperators

theorem Prove2MeErdosHajnalVectorColoring.hall_separation :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, m ≤ n ∧ ∃ G : SimpleGraph (Fin m), HallBound G (4+ε) ∧
        ∀ t : ℝ, 1 < t → t < c*Real.sqrt (Real.log (Real.log n)) → ¬ VectorColor G t := by sorry
