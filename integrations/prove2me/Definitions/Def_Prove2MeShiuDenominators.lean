import Mathlib

namespace Prove2MeShiuDenominators

def denominator (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)).den

def commonMultiple (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

noncomputable def count (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n => denominator n = commonMultiple n).card

end Prove2MeShiuDenominators
