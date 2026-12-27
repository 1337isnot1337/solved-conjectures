import Definitions.Def_Prove2MeErdosPolynomialSampling

open Prove2MeErdosPolynomialSampling

theorem Prove2MeErdosPolynomialSampling.sharp_sampling_bound :
    ∀ n : ℕ, 1 ≤ n →
      (∃ w : Fin (n + 1) → ℂ, IsUnitTuple w ∧ IsSamplingMinimum w (sharpValue n)) ∧
      ∀ w : Fin (n + 1) → ℂ, IsUnitTuple w →
        ∃ a : ℝ, IsSamplingMinimum w a ∧ a ≤ sharpValue n ∧
          (a = sharpValue n ↔ IsRegularDesign w) := by sorry
