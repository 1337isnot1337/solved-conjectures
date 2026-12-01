import Definitions.Def_Prove2MeFranklHighGirthFrequencies

open Prove2MeFranklHighGirthFrequencies

open scoped BigOperators

theorem Prove2MeFranklHighGirthFrequencies.high_girth {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (hk : 3 ≤ k)
    (F : Finset (Finset V)) (hU : ∀ B ∈ F, B.card=k) (hD : ThreeRegular F) (hG : GirthAtLeast F 16) :
    ∀ x, 518208*(Generated F).card ≤ 1000000*frequency F x := by sorry
