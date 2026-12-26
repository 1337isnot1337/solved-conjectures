import Mathlib

namespace Prove2MeErdosPolynomialPeaks

open scoped Classical

noncomputable def intervalNorm (P : Polynomial ℂ) : ℝ :=
  sSup ((fun x : ℝ => ‖P.eval (x : ℂ)‖) '' Set.Icc (-1) 1)

noncomputable def windowCount (P : Polynomial ℂ) (n : ℕ) (θ t : ℝ) : ℕ :=
  (P.roots.filter fun z : ℂ =>
    z.im = 0 ∧ z.re ∈ Set.uIcc (Real.cos (θ - t / (n : ℝ)))
      (Real.cos (θ + t / (n : ℝ)))).card

def HasCombinedCount (P : Polynomial ℂ) (n : ℕ) (θ d t₁ R : ℝ) : Prop :=
  ∀ t : ℝ, t₁ < t → t < R → 2 * d * t / Real.pi < (windowCount P n θ t : ℝ)

noncomputable def peakScale (d R : ℝ) : ℝ :=
  if d < 1 then 1 else
    let u := Real.pi / (4 * d)
    let K := 2 * d / Real.pi * Real.log (Real.cos u / Real.sin u)
    Real.exp (-(K * R)) / Real.sqrt R

end Prove2MeErdosPolynomialPeaks
