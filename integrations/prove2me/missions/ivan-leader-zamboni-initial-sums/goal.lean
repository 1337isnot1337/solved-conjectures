import Definitions.Def_Prove2MeInitialSums

open Prove2MeInitialSums

theorem Prove2MeInitialSums.density_initial_sums (q : ℕ) (hq : 2 ≤ q) (A : Set ℕ) (hd : DenseIntervals A) :
    ∃ y : ℕ → ℕ, StrictMono y ∧ (∀ i, 0 < y i) ∧
      ∀ k : ℕ, ∀ a : ℕ → ℕ, a 0 = 1 → a k = 1 →
        (∀ i ≤ k, a i = 1 ∨ a i = q) →
        (∑ i ∈ Finset.range (k+1), a i * y i) ∈ A := by sorry
