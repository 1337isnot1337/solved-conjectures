import Definitions.Def_Prove2MeHornakWozniakAVD

open Prove2MeHornakWozniakAVD

open scoped BigOperators

theorem Prove2MeHornakWozniakAVD.admissible_four_arms (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H₃ : Admissible ![a,b,c] (a+b-2)) (H₄ : Admissible ![2,a,b,c] (a+b-2)) :
    AVD ![2,a,b,c] := by sorry
