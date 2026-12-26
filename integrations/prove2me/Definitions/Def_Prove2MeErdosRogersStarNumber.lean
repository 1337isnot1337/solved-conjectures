import Mathlib

namespace Prove2MeErdosRogersStarNumber

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def meetingTiles {n : ℕ} (T : Set (Set (Space n))) (K : Set (Space n)) :
    Set (Set (Space n)) :=
  {D ∈ T | (K ∩ D).Nonempty}

def HasTilingWithStarAtMost (n k : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)),
    (∀ x : Space n, ∃ C ∈ T, x ∈ C) ∧
    (∀ K : Set (Space n), IsCompact K → (meetingTiles T K).Finite) ∧
    (∀ C ∈ T, IsClosed C ∧ Convex ℝ C ∧ (interior C).Nonempty) ∧
    (∀ C ∈ T, ∀ D ∈ T, C ≠ D → Disjoint (interior C) (interior D)) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ C ∈ T, ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ R) ∧
    ∀ C ∈ T, (meetingTiles T C).encard ≤ k

end Prove2MeErdosRogersStarNumber
