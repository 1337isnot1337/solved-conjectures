import Mathlib

namespace Prove2MeIntegerCutoffs

def admissible (t k : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 0 < a ∧ k*a < t) ∧ ∀ B ⊆ A, (∑ b ∈ B, b) ≠ t

def maximumSize (t k q : ℕ) : ℕ :=
  let N := (t-1)/k
  if k = 1 then t/2 else if q ≤ k then N/q + q - 2
  else N - (t - (k+1).choose 2)/(k+1) + k - 1

end Prove2MeIntegerCutoffs
