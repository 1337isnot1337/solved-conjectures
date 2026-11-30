import Mathlib

namespace Prove2MePinnedDistance

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pinnedCount (P : Finset Plane) (p : Plane) : ℕ := by
  classical
  exact ((P.erase p).image (dist p)).card

def noFourCocircular (P : Finset Plane) : Prop :=
  ∀ (c : Plane) (r : ℝ), (P.filter (fun p => dist c p = r)).card ≤ 3

def noThreeCollinear (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

end Prove2MePinnedDistance
