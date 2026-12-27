import Mathlib

namespace Prove2MeErdosPurdySphericalTriangles

abbrev Site := EuclideanSpace ℝ (Fin 3)

noncomputable def triangleCount (P : Finset Site) (a b c : ℝ) : ℕ := by
  classical
  exact ((P.powersetCard 3).filter fun T =>
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∃ t : ℝ, 0 < t ∧
        dist x y = t * a ∧ dist y z = t * b ∧ dist z x = t * c).card

end Prove2MeErdosPurdySphericalTriangles
