import Mathlib

namespace Prove2MeBetaPrimeConvolution

noncomputable def gammaRatio (a b : ℝ) : ℝ :=
  Real.Gamma (a+b) / (Real.Gamma a * Real.Gamma b)

noncomputable def beta (a b : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal (if 0 < x ∧ x < 1 then gammaRatio a b * x^(a-1) * (1-x)^(b-1) else 0))

noncomputable def betaPrime (a b : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal (if 0 < x then gammaRatio a b * x^(a-1) / (1+x)^(a+b) else 0))

end Prove2MeBetaPrimeConvolution
