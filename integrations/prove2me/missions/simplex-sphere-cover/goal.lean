import Definitions.Def_Prove2MeSimplexCover

open scoped Classical

open Prove2MeSimplexCover

theorem Prove2MeSimplexCover.improve_ball_cover (n : ℕ) (hn : 5 ≤ n) :
    ∃ d : ℝ, 0 ≤ d ∧ d < benchmark n ∧
      ∃ C : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)),
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 → ∃ i, x ∈ C i) ∧
        ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ d := by sorry
