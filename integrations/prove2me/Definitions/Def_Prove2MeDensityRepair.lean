import Mathlib

open Filter
open scoped Topology Pointwise

namespace Prove2MeDensityRepair

open scoped Classical in
noncomputable def freq (A : Set ℕ) (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter (· ∈ A)).card : ℝ) / n

def diffSet (A B : Set ℕ) : Set ℕ := (A \ B) ∪ (B \ A)

def denseResidues (B : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ a : ℕ, a < m → ∃ b ∈ B, b % m = a

end Prove2MeDensityRepair
