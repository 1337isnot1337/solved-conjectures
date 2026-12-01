import Definitions.Def_Prove2MeTokenChromatic

open Prove2MeTokenChromatic

open scoped BigOperators

theorem Prove2MeTokenChromatic.counterexample  :
    ∃ G : SimpleGraph (Fin 11), G.chromaticNumber = 6 ∧ (tokenGraph G).chromaticNumber = 5 := by sorry
