import Definitions.Def_Prove2MeLurothDiameterThreshold

open Prove2MeLurothDiameterThreshold

open scoped BigOperators

theorem Prove2MeLurothDiameterThreshold.residue_threshold (n : ℕ) (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) :
    CoversResidues (familySum k) ↔ 1 ≤ totalDiameter k := by sorry
