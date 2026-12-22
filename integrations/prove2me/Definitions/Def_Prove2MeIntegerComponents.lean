import Mathlib

namespace Prove2MeIntegerComponents

open scoped Classical in
noncomputable def freq (A : Set ℕ) (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter (· ∈ A)).card : ℝ) / n

noncomputable def leastFreq (A : Set ℕ) (N : ℕ) : ℝ :=
  sInf (freq A '' Set.Icc 1 N)

end Prove2MeIntegerComponents
