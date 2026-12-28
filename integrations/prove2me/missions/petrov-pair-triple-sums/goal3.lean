import Definitions.Def_Prove2MePetrovSums

open Prove2MePetrovSums

theorem Prove2MePetrovSums.higher_orders (A : Finset ℤ) (k : ℕ) (hk : 1 ≤ k) (h : 2*k + 2 ≤ A.card) :
    (1 + 1 / (2 : ℝ) ^ (12*k^2) - (k : ℝ) / A.card) * W A k ≤ (W A (k+1) : ℝ) := by sorry
