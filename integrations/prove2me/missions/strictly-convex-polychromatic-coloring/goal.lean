import Definitions.Def_Prove2MeStrictConvexColoring

open Prove2MeStrictConvexColoring

open scoped BigOperators

theorem Prove2MeStrictConvexColoring.strict_convex_counterexample :
    ∃ (norm : Point → ℝ) (x : ℕ → Point),
      StrictNorm norm ∧ Function.Injective x ∧ (∃ R : ℝ, ∀ i, norm (x i) ≤ R) ∧
      ∀ c : Point → ℕ, ∃ (y : ℕ → Point) (k : ℕ),
        (∀ i j, norm (y i - y j) = norm (x i - x j)) ∧ (∀ i, c (y i) ≠ k) := by sorry
