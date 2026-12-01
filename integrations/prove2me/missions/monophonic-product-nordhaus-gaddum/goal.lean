import Definitions.Def_Prove2MeMonophonicProductCounterfamily

open Prove2MeMonophonicProductCounterfamily

open scoped BigOperators

theorem Prove2MeMonophonicProductCounterfamily.all_prism_lengths (s : ℕ) (hs : 3 ≤ s) :
    ∃ G : SimpleGraph (Fin (15*s)),
      monophonic G = (13*s+1)/2 ∧ monophonic Gᶜ = 9*s ∧
      (15*s+1)^2 < 4 * monophonic G * monophonic Gᶜ := by sorry
