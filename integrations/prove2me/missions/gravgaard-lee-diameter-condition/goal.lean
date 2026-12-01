import Definitions.Def_Prove2MeLurothDiameterThreshold

open Prove2MeLurothDiameterThreshold

open scoped BigOperators

theorem Prove2MeLurothDiameterThreshold.full_positive_hull (n : ℕ) (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i)
    (h : 1 ≤ totalDiameter k) :
    familySum k = Set.Ioc 0 (totalDiameter k) := by sorry
