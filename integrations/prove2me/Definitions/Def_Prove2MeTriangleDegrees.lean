import Mathlib

namespace Prove2MeTriangleDegrees

/-- The ambient degrees of the vertices of one triangle, in nonincreasing order. -/
def HasTriangleDegrees {n : ℕ} (G : SimpleGraph (Fin n)) (d₁ d₂ d₃ : ℕ) : Prop :=
  d₃ ≤ d₂ ∧ d₂ ≤ d₁ ∧
  ∃ x y z : Fin n, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    (G.neighborSet x).ncard = d₁ ∧
    (G.neighborSet y).ncard = d₂ ∧
    (G.neighborSet z).ncard = d₃

end Prove2MeTriangleDegrees
