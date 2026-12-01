import Mathlib

namespace Prove2MeSimonStableInfimum

open MeasureTheory

def Stable (α : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Ioi 0)=1 ∧
    ∀ t : ℝ, 0 ≤ t → (∫ z : ℝ, Real.exp (-t*z) ∂μ)=Real.exp (-(t^α))

noncomputable def factorDensity (α x : ℝ) : ℝ :=
  if 0 < x then
    -Real.sin (Real.pi/α)/Real.pi *
      (x^(1/α-2)*(1+x))/(x^(2/α)-2*x^(1/α)*Real.cos (Real.pi/α)+1)
  else 0

noncomputable def factor (α : ℝ) : Measure ℝ :=
  if α=1/2 then Measure.dirac 1
  else volume.withDensity (fun x : ℝ => ENNReal.ofReal (factorDensity α x))

noncomputable def normalized (α : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod (factor α)).map (fun p : ℝ×ℝ => Real.Gamma (1+α)*p.1^(-α)*p.2)

def ConvexOrder (μ ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Ioi 0) f → Integrable f μ → Integrable f ν →
    (∫ x : ℝ, f x ∂μ) ≤ ∫ x : ℝ, f x ∂ν

end Prove2MeSimonStableInfimum
