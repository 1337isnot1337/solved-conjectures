import Definitions.Def_Prove2MeHornakWozniakAVD

open Prove2MeHornakWozniakAVD

open scoped BigOperators

theorem Prove2MeHornakWozniakAVD.admissible_tripods (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (H : Admissible ![a,b,c] (a+b-2)) :
    AVD ![a,b,c] := by sorry
