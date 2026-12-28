import Definitions.Def_Prove2MePetrovSums

open Prove2MePetrovSums

theorem Prove2MePetrovSums.sharp_limit : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ A : Finset ℤ, A.card = n → 5/4 - ε ≤ (W A 3 : ℝ) / W A 2) ∧
    ∃ A : Finset ℤ, A.card = n ∧ (W A 3 : ℝ) / W A 2 ≤ 5/4 + ε := by sorry
