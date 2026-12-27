import Definitions.Def_Prove2MeErdosSphericalCapDiscrepancy

open Prove2MeErdosSphericalCapDiscrepancy

theorem Prove2MeErdosSphericalCapDiscrepancy.sharp_uniform_discrepancy :
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∃ a : ℝ, 0 < a ∧ IsProductMinimum n a ∧
        ∀ b : ℝ, b ∈ Set.Icc 0 B →
          (∀ X : Fin n → SpherePoint, MeetsBudget X a b →
            ∀ p : SpherePoint, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
              |capExcess X p t| ≤ leadingTerm n b + C * Real.sqrt n) ∧
          (∃ X : Fin n → SpherePoint, MeetsBudget X a b ∧
            (0 < b → Function.Injective X) ∧
            ∃ p : SpherePoint, ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧
              leadingTerm n b - C * Real.sqrt n ≤ capExcess X p t) := by sorry
