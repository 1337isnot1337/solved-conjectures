import Definitions.Def_Prove2MeErdosPurdySphericalTriangles

open Prove2MeErdosPurdySphericalTriangles

theorem Prove2MeErdosPurdySphericalTriangles.uniform_triangle_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (o : Site) (r : ℝ), 0 < r →
      ∀ P : Finset Site, (∀ p ∈ P, dist p o = r) →
      ∀ a b c : ℝ, 0 < a → a ≤ b → b ≤ c → c < a + b →
        (triangleCount P a b c : ℝ) ≤ C * (P.card : ℝ) ^ ((12 : ℝ) / 7 + ε) := by sorry
