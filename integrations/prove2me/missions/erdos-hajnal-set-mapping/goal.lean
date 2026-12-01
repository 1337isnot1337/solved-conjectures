import Definitions.Def_Prove2MeErdosHajnalSetMappingUpperBound

open Prove2MeErdosHajnalSetMappingUpperBound

open scoped BigOperators

theorem Prove2MeErdosHajnalSetMappingUpperBound.exterior_upper_bound :
    ∃ C : ℝ, ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ h : ℕ, h ≤ n ∧ (h : ℝ) ≤ log2 n+log2 (log2 n)+C ∧
      ∃ f : Finset (Fin n) → Fin n, Exterior f ∧ ExteriorCovers f h := by sorry
