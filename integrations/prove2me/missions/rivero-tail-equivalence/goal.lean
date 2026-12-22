import Definitions.Def_Prove2MeRiveroOscillation

open Filter MeasureTheory
open scoped ENNReal Topology

open Prove2MeRiveroOscillation

theorem Prove2MeRiveroOscillation.separated_limits :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ levy μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atBot) ∧
      (∀ x : ℝ, 0 < μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}) ∧
      ∃ a b : ℝ, a < 13 ∧ 131 < b ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) - 1)) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) + 1)) atTop (𝓝 b) := by sorry
