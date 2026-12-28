import Mathlib

namespace Prove2MeSelfNormalCantor

open Filter
open scoped Classical

noncomputable section

open MeasureTheory

def digit (b : ℕ) (x : ℝ) (i : ℕ) : ℕ :=
  ⌊(b : ℝ) * Int.fract ((b : ℝ)^i * x)⌋₊

def cantorSample (u : ℝ) : ℝ :=
  ∑' i : ℕ, 2 * (digit 2 u i : ℝ) / (3 : ℝ)^(i+1)

def step (b x : ℝ) : ℝ := Int.fract (b*x)

def Generic (b : ℝ) : Prop :=
  1 < b ∧ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1) = 1 ∧
    μ ≪ volume ∧ MeasurePreserving (step b) μ μ ∧
    ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f ((step b)^[i] 1)) / n)
        atTop (nhds (∫ x, f x ∂μ))

end

end Prove2MeSelfNormalCantor
