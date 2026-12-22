import Definitions.Def_Prove2MeRestrictedBases

open Prove2MeRestrictedBases

theorem Prove2MeRestrictedBases.upper_tail (A : Finset ℕ) (N : ℕ) (hK : 100000 ≤ A.card)
    (hN : 403 * A.card^2 ≤ 1000 * N) (hA : coversThrough A N) :
    4 * A.card < 1000000 * (A.filter fun x => 500001 * N < 1000000 * x).card := by sorry
