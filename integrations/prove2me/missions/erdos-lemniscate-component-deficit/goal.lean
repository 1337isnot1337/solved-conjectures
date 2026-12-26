import Definitions.Def_Prove2MeErdosLemniscateComponentDeficit

open Prove2MeErdosLemniscateComponentDeficit

theorem Prove2MeErdosLemniscateComponentDeficit.odd_degree_component_bounds :
    IsCompact twoOvals ∧
    Filter.Tendsto (fun k : ℕ => feketeDiameter twoOvals (k + 2)) Filter.atTop (nhds (1 : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → Odd n →
      (∀ z : Fin n → ℂ, (∀ i, z i ∈ twoOvals) →
        Finite (ClosedComponents z) ∧
        (Nat.card (ClosedComponents z) : ℝ) ≤ (n : ℝ) + 1 - Real.sqrt (n : ℝ) / 100) ∧
      ∃ z : Fin n → ℂ, (∀ i, z i ∈ twoOvals) ∧ Function.Injective z ∧
        Finite (ClosedComponents z) ∧
        (n : ℝ) - C * Real.sqrt (n : ℝ) ≤ (Nat.card (ClosedComponents z) : ℝ) := by sorry
