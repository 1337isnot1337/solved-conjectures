import Mathlib

namespace Prove2MeSiteCenteredDistances

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pinnedCount (P : Finset Plane) (p : Plane) : ℕ := by
  classical
  exact ((P.erase p).image (dist p)).card

end Prove2MeSiteCenteredDistances
