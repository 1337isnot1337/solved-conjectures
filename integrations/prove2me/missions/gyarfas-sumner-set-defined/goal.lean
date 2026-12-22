import Definitions.Def_Prove2MeEdgeStableForest

open Prove2MeEdgeStableForest

theorem Prove2MeEdgeStableForest.polynomial_bound (m D : ℕ) (F : SimpleGraph (Fin m))
    (hF : F.IsAcyclic) :
    ∃ C k : ℕ, ∀ n w : ℕ, ∀ G : SimpleGraph (Fin n),
      ¬ rankAtLeast G (D+1) Set.univ → ¬ containsForest F G →
      G.CliqueFree (w+1) → G.Colorable (C * (w+1)^k) := by sorry
