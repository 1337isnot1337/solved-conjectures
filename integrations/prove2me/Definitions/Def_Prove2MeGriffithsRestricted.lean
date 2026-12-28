import Mathlib

namespace Prove2MeGriffithsRestricted

def W (A : Finset ℤ) (j : ℕ) : ℕ :=
  ((A.powersetCard j).image fun B => ∑ b ∈ B, b).card

noncomputable def P (A : Finset ℤ) (j : ℕ) : ℝ :=
  (W A j : ℝ) / A.card.choose j

end Prove2MeGriffithsRestricted
