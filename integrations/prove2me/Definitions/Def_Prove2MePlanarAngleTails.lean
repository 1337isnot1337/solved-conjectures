import Mathlib

open Filter
open scoped Classical Topology

namespace Prove2MePlanarAngleTails

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def noThreeCollinear (P : Finset Plane) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set Plane)

/-- The middle point is the vertex. Swapping the two distinct endpoints counts
the same angle twice in the filtered product. -/
noncomputable def angleCount (P : Finset Plane) (p : ℝ → Prop) : ℕ :=
  ((P.product (P.product P)).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      p (EuclideanGeometry.angle t.1 t.2.1 t.2.2))).card / 2

/-- For fixed p, the minimum count is attained at every size n ≥ 3.
Its proportion among all angles tends to L. -/
def IsLimitOfMinima (p : ℝ → Prop) (L : ℝ) : Prop :=
  ∃ m : ℕ → ℕ,
    (∀ n : ℕ, 3 ≤ n →
      IsLeast {k : ℕ | ∃ P : Finset Plane,
        P.card = n ∧ noThreeCollinear P ∧ angleCount P p = k} (m n)) ∧
    Tendsto (fun n : ℕ => (m n : ℝ) / (3 * (Nat.choose n 3 : ℝ))) atTop (𝓝 L)

end Prove2MePlanarAngleTails
