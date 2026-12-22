import Mathlib

open scoped Classical

namespace Prove2MeRuzsaSlowBases

noncomputable def count (A : Set ℕ) (n : ℕ) : ℝ :=
  ((Finset.range (n+1)).filter fun i => i ∈ A ∧ n-i ∈ A).card

noncomputable def scale (α : ℝ) (n : ℕ) : ℝ :=
  Real.log n / (Real.log (Real.log n)) ^ α

end Prove2MeRuzsaSlowBases
