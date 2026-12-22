import Mathlib

open Filter
open scoped Topology Pointwise

namespace Prove2MeDensityFreiman

open scoped Classical in
noncomputable def freq (A : Set ℕ) (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter (· ∈ A)).card : ℝ) / n

def bohr {s : ℕ} (θ ρ : Fin s → ℝ) : Set ℕ :=
  {n | 0 < n ∧ ∀ i, ∃ k : ℤ, |(n : ℝ) * θ i - k| ≤ ρ i}

end Prove2MeDensityFreiman
