import Mathlib

namespace Prove2MeFatBodyIntersections

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def ApexForest {q : ℕ} (H : SimpleGraph (Fin q)) : Prop :=
  ∃ a : Fin q, (H.induce {i | i ≠ a}).IsAcyclic

def Fat {d : ℕ} (α : ℝ) (A : Set (Space d)) : Prop :=
  IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty ∧
    ∃ x, Metric.closedBall x (Metric.diam A / α) ⊆ A

end Prove2MeFatBodyIntersections
