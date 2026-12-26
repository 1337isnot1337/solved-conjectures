import Definitions.Def_Prove2MeErdosReddyMonotoneRationalApproximation

open Filter Prove2MeErdosReddyMonotoneRationalApproximation
open scoped Topology

theorem Prove2MeErdosReddyMonotoneRationalApproximation.sharp_monotone_obstruction :
    (∀ (τ : ℝ) (η : ℕ → ℝ), 0 < τ → (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
      ∃ (f : ℝ → ℝ) (F : ℂ → ℂ), EntireExtension f F ∧ HasOrderAndType F (1 / 2) τ ∧
        f 0 = 1 ∧ (∀ x : ℝ, 0 ≤ x → 0 < deriv f x ∧ 1 ≤ f x ∧ f x < 2) ∧
        Tendsto f atTop (𝓝 2) ∧
        SlowConvergence η (fun x => 1 / f x) ∧ SlowConvergence η f ∧
        SlowConvergence η (fun x => 1 / (3 - f x)) ∧ SlowConvergence η (fun x => 3 - f x)) ∧
    (∀ F : ℂ → ℂ, Differentiable ℂ F →
      (∃ B : ℝ, ∀ x : ℝ, 0 ≤ x → ‖F (x : ℂ)‖ ≤ B) →
      (∀ c : ℝ, 0 < c → GrowthBound F (1 / 2) c) →
      ∀ z : ℂ, F z = F 0) ∧
    ∀ (ρ α : ℝ) (k : ℕ), 1 / 2 ≤ ρ → 0 < α →
      let p := (k : ℝ) + α / ρ
      (∀ (f : ℝ → ℝ) (F : ℂ → ℂ) (L : ℝ), EntireExtension f F →
        (∃ c : ℝ, 0 < c ∧ GrowthBound F ρ c) → TailBound f L α →
        DerivativeCondition k f →
        UpperRate p f ∧
        ((∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, 0 ≤ x → m ≤ |f x|) →
          UpperRate p (fun x => 1 / f x))) ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ (f : ℝ → ℝ) (F : ℂ → ℂ), EntireExtension f F ∧ HasOrderAndType F ρ τ ∧
          (∀ x : ℝ, 0 ≤ x → 1 ≤ f x ∧ f x ≤ 2) ∧ SharpRateForBoth p f ∧
          (k = 0 → TailBound f 1 α ∧
            ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * x ^ (-α) ≤ f x - 1) ∧
          (0 < k → f 0 = 1 ∧
            (∃ c : ℝ, 0 < c ∧ Tendsto (fun x : ℝ => (2 - f x) * x ^ α) atTop (𝓝 c)) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ x : ℝ, 0 ≤ x →
              0 < (-1 : ℝ) ^ (j - 1) * iteratedDeriv j f x) ∧
            (∀ j : ℕ, j ≤ k → ∀ x : ℝ, 0 ≤ x →
              0 < (-1 : ℝ) ^ j * iteratedDeriv j (fun t : ℝ => 3 - f t) x) ∧
            SharpRateForBoth p (fun x => 3 - f x)) := by sorry
