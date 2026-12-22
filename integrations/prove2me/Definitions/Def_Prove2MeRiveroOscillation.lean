import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Prove2MeRiveroOscillation

def levy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  Measurable (fun p : ℝ × Ω => X p.1 p.2) ∧
  (∀ᵐ ω ∂μ, X 0 ω = 0 ∧
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun u => X u ω) (𝓝[>] t) (𝓝 (X t ω))) ∧
    (∀ t : ℝ, 0 < t → ∃ y, Tendsto (fun u => X u ω) (𝓝[<] t) (𝓝 y))) ∧
  ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t →
    ∀ (k : ℕ) (u : Fin k → ℝ), (∀ i, u i ∈ Set.Icc 0 s) →
    ∀ (A : Set (Fin k → ℝ)) (B : Set ℝ), MeasurableSet A → MeasurableSet B →
      μ {ω | (fun i => X (u i) ω) ∈ A ∧ X (s+t) ω - X s ω ∈ B} =
        μ {ω | (fun i => X (u i) ω) ∈ A} * μ {ω | X t ω ∈ B}

noncomputable def ratio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ → Ω → ℝ) (x : ℝ) : ℝ :=
  (μ {ω | ENNReal.ofReal (Real.exp x) <
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (X t ω))}).toReal /
  (μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}).toReal

end Prove2MeRiveroOscillation
