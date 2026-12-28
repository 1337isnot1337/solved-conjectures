import Mathlib

namespace Prove2MeRosenGreedy

def pairs (a : ℕ → ℕ) (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, ((Finset.range (j+1)).filter fun i => a i + a j ≤ n).card

def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ StrictMono a ∧
    ∀ k : ℕ, 1 ≤ k → IsLeast {m : ℕ | a k < m ∧ pairs a k m < m} (a (k+1))

end Prove2MeRosenGreedy
