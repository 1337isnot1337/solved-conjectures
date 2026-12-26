import Definitions.Def_Prove2MeGirthSix

open Prove2MeGirthSix

theorem Prove2MeGirthSix.literal_extremum (n : ℕ) (hn : 10 ≤ n) :
    (∀ G : SimpleGraph (Fin n), LiteralAdmissible G → G.edgeSet.ncard ≤ 2 * n - 7) ∧
    (∀ G : SimpleGraph (Fin n),
      (LiteralAdmissible G ∧ G.edgeSet.ncard = 2 * n - 7) ↔ IsHeawood G) ∧
    (15 ≤ n → ∃ G : SimpleGraph (Fin n),
      LiteralAdmissible G ∧ G.edgeSet.ncard = 2 * n - 8) := by sorry
