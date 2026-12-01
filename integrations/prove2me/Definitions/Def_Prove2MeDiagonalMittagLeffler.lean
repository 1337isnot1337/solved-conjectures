import Mathlib

namespace Prove2MeDiagonalMittagLeffler

noncomputable def diagonal (a : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ)^n / Real.Gamma (a*n+a)

end Prove2MeDiagonalMittagLeffler
