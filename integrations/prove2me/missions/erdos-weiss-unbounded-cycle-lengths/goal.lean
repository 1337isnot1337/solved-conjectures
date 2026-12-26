import Definitions.Def_Prove2MeErdosWeiss

open Prove2MeErdosWeiss
open scoped NNReal ENNReal

theorem Prove2MeErdosWeiss.full_ray_with_unique_all_lengths_realization :
    ∃ a x : ℕ → ℝ≥0,
      let D := cost a x (Equiv.refl ℕ)
      IsStrictPair a x ∧ D < ⊤ ∧
      ¬ HasDivergentNullProducts a x ∧
      (∀ σ : Equiv.Perm ℕ, D ≤ cost a x σ) ∧
      (∀ t : ℝ≥0∞, D ≤ t → ∃ σ : Equiv.Perm ℕ, cost a x σ = t ∧
        ∀ i : ℕ, 0 < Function.minimalPeriod σ i) ∧
      (∃ τ : Equiv.Perm ℕ, cost a x τ = D + 1 ∧
        (∀ σ : Equiv.Perm ℕ, cost a x σ = D + 1 → σ = τ) ∧
        Set.Infinite {i : ℕ | τ i = i} ∧
        ∀ n : ℕ, 2 ≤ n → ∃ i : ℕ, Function.minimalPeriod τ i = n ∧
          ∀ j : ℕ, Function.minimalPeriod τ j = n → Equiv.Perm.SameCycle τ i j) ∧
      ∀ r : ℕ, 1 ≤ r → ∀ σ : Equiv.Perm ℕ,
        (∀ i : ℕ, Function.minimalPeriod σ i ∈ Set.Icc 1 r) →
        cost a x σ ≤ D + 1 →
        cost a x σ + (Nat.factorial (r + 1) : ℝ≥0∞)⁻¹ ≤ D + 1 := by sorry
