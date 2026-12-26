import Definitions.Def_Prove2MeErdosPathIrregular

open Prove2MeErdosPathIrregular

theorem Prove2MeErdosPathIrregular.simultaneous_induced_host (t : ℕ) (ht : 2 ≤ t)
    (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      Nonempty (SimpleGraph.Embedding G H) ∧ IsPathIrregular H (2 * t) ∧
      ∀ k : ℕ, Odd k → k ≤ 3 * t - 2 → IsPathIrregular H k := by sorry
