import Mathlib

namespace Prove2MeBariczPogany

open scoped BigOperators

noncomputable def raw (ν : ℝ) (n : ℕ) : ℝ :=
  (-1:ℝ)^n * (∏ k ∈ Finset.range n, (4*ν^2-(2*(k:ℝ)+1)^2)) /
    (8^n*(Nat.factorial n:ℝ))

noncomputable def quotient (ν : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (raw ν) * (PowerSeries.mk (raw (ν+1)))⁻¹

end Prove2MeBariczPogany
