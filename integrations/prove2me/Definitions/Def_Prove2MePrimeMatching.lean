import Mathlib

open Filter
open scoped Classical Topology

namespace Prove2MePrimeMatching

def primesUpTo (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter Nat.Prime

noncomputable def lengthNeeded (n m : ℕ) : ℕ :=
  sInf {h : ℕ | ∃ f : ℕ → ℕ, Set.InjOn f (primesUpTo n : Set ℕ) ∧
    ∀ p ∈ primesUpTo n, m < f p ∧ f p ≤ m+h ∧ p ∣ f p}

noncomputable def meanLength (n : ℕ) : ℝ :=
  let M := ∏ p ∈ primesUpTo n, p
  (∑ m ∈ Finset.Icc 1 M, (lengthNeeded n m : ℝ)) / M

end Prove2MePrimeMatching
