import Mathlib

namespace Prove2MeSlidingRows

def Starts (a : ℕ →₀ ℤ) (i : ℕ) : Prop :=
  i ∈ a.support ∧ ∀ j ∈ a.support, i ≤ j

def Endpoints (a : ℕ →₀ ℤ) : Prop :=
  ∃ i j : ℕ, Starts a i ∧ j ∈ a.support ∧
    (∀ l ∈ a.support, l ≤ j) ∧ a i = 1 ∧ a j = 1

end Prove2MeSlidingRows
