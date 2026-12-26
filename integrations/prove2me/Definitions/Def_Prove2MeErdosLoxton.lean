import Mathlib

namespace Prove2MeErdosLoxton

noncomputable def firstPrimeProduct (h : ℕ) : ℕ :=
  ∏ i ∈ Finset.range h, Nat.nth Nat.Prime i

def HasChainSum (m n : ℕ) : Prop :=
  ∃ (k : ℕ) (a : Fin (k + 1) → ℕ),
    (∀ i, 0 < a i) ∧ StrictMono a ∧
    (∀ i j : Fin (k + 1), i < j → a i ∣ a j) ∧
    a (Fin.last k) ∣ m ∧ (∑ i, a i) = n

noncomputable def chainSumCount (m : ℕ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ∧ HasChainSum m n}

end Prove2MeErdosLoxton
