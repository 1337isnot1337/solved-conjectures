import Definitions.Def_Prove2MeNguyenSplitting

open Prove2MeNguyenSplitting

theorem Prove2MeNguyenSplitting.four_vertex_counterexamples
    (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 256) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 / x ^ 4 < (n : ℝ) ∧
      ∃ G : SimpleGraph (Fin n),
        (¬ ∃ ℓ : ℕ, 1 / Real.sqrt y ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ 1 / x ∧
          HasPureBlockade G ℓ ((n : ℝ) / (ℓ : ℝ) ^ 8)) ∧
        (¬ ∃ S : Finset (Fin n), y ^ 2 * (n : ℝ) ≤ (S.card : ℝ) ∧
          FourSplittable G S x) := by sorry
