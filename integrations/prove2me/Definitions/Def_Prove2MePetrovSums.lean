import Mathlib

namespace Prove2MePetrovSums

def W (A : Finset ℤ) (j : ℕ) : ℕ :=
  ((A.powersetCard j).image fun B => ∑ b ∈ B, b).card

end Prove2MePetrovSums
