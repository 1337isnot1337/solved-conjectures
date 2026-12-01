import Definitions.Def_Prove2MeFranklHighGirthFrequencies

open Prove2MeFranklHighGirthFrequencies

open scoped BigOperators

theorem Prove2MeFranklHighGirthFrequencies.linearity {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (hk : 15 ≤ k)
    (F : Finset (Finset V)) (hU : ∀ B ∈ F, B.card=k) (hD : ThreeRegular F)
    (hL : ∀ B ∈ F, ∀ D ∈ F, B ≠ D → (B ∩ D).card ≤ 1) :
    ∀ x, 657*(Generated F).card ≤ 1000*frequency F x := by sorry
