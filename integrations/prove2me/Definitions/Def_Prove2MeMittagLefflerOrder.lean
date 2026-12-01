import Mathlib

namespace Prove2MeMittagLefflerOrder

def StableLaw (a : ℝ) (μ : MeasureTheory.Measure ℝ) : Prop :=
  μ (Set.Iic 0) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
    (∫ x, Real.exp (-t*x) ∂μ) = Real.exp (-(t^a))

noncomputable def scaledTail (a : ℝ) (μ : MeasureTheory.Measure ℝ) (z : ℝ) : ENNReal :=
  μ {x | z < x^(-a) / Real.Gamma (1-a)}

end Prove2MeMittagLefflerOrder
