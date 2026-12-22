import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Prove2MeRenewalUniqueness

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

def solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → ℝ)
    (q : ℝ) (k : ℝ → ℝ≥0∞) : Prop :=
  Measurable k ∧ (∫⁻ t in Set.Ioi (0 : ℝ), k t) = 1 ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (∫⁻ x in Set.Ioi t, k x) =
        ∫⁻ ω, (∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-q * s)) * k (t * Real.exp (-X s ω))) ∂μ

end Prove2MeRenewalUniqueness
