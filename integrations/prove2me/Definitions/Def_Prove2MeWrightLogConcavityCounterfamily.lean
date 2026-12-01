import Mathlib

namespace Prove2MeWrightLogConcavityCounterfamily

noncomputable def density (a b x : ℝ) : ℝ :=
  Real.Gamma (a+b) *
    ∑' n : ℕ, (-x)^n / ((n.factorial : ℝ)*Real.Gamma (b-a*n))

noncomputable def thresholdExpression (a b : ℝ) : ℝ :=
  ((Real.Gamma (b-a))⁻¹)^2 -
    ((Real.Gamma b) * Real.Gamma (b-2*a))⁻¹

def MidpointFailure (a b : ℝ) : Prop :=
  ∃ h : ℝ, 0<h ∧ h<1/2 ∧
    (density a b (1/2))^2 < density a b (1/2-h) * density a b (1/2+h)

end Prove2MeWrightLogConcavityCounterfamily
