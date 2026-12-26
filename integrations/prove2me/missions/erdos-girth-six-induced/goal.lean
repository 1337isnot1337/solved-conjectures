import Definitions.Def_Prove2MeGirthSix

open Prove2MeGirthSix

theorem Prove2MeGirthSix.induced_extremum (n : ℕ) (hn : 10 ≤ n) :
    (∀ G : SimpleGraph (Fin n), InducedAdmissible G → G.edgeSet.ncard ≤ 2 * n - 7) ∧
    (26 ≤ n → ∃ G : SimpleGraph (Fin n),
      InducedAdmissible G ∧ G.edgeSet.ncard = 2 * n - 7) := by sorry
