import Mathlib

namespace Prove2MePrimeFactorFluctuations

def arithmeticCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m => n < m + m.primeFactors.card)).card

noncomputable def quarterRoot (n : ℕ) : ℝ :=
  let L := Real.log (Real.log n)
  ((arithmeticCount n : ℝ) - L) / L^((1 : ℝ) / 4)

noncomputable def sqrtScaled (n : ℕ) : ℝ :=
  let L := Real.log (Real.log n)
  ((arithmeticCount n : ℝ) - L) / Real.sqrt L

noncomputable def proportion (X : ℕ) (S : Set ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 X).filter (fun n => n ∈ S)).card : ℝ) / X

noncomputable def gaussianCDF (t : ℝ) : ℝ :=
  let v := (Real.sqrt Real.pi)⁻¹
  ∫ x in Set.Iic t, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x^2) / (2 * v))

end Prove2MePrimeFactorFluctuations
