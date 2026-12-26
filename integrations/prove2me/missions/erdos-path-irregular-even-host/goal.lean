import Definitions.Def_Prove2MeErdosPathIrregular

open Prove2MeErdosPathIrregular

theorem Prove2MeErdosPathIrregular.even_induced_host (k : ℕ) (hk : 2 ≤ k) (he : Even k)
    (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      Nonempty (SimpleGraph.Embedding G H) ∧ IsPathIrregular H k := by sorry
