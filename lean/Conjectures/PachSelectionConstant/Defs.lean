import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Pach's selection constant

`IsPachConstant d c` is the property in Pach's theorem for dimension `d` and the constant `c`, and
`pachConstant d` is the supremum of all constants with this property.
-/

namespace PachSelectionConstant

/-- For any `n`-element sets `X 0, …, X d` in `ℝ^d` there are a point `p` and subsets `Y i ⊆ X i`
with at least `c * n` elements such that `p` lies in every closed simplex with one vertex in each
`Y i`. -/
def IsPachConstant (d : ℕ) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (X : Fin (d + 1) → Finset (Fin d → ℝ)), (∀ i, (X i).card = n) →
    ∃ (p : Fin d → ℝ) (Y : Fin (d + 1) → Finset (Fin d → ℝ)),
      (∀ i, Y i ⊆ X i) ∧ (∀ i, c * n ≤ (Y i).card) ∧
        ∀ y : Fin (d + 1) → Fin d → ℝ, (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y)

/-- Pach's selection constant in dimension `d`. -/
noncomputable def pachConstant (d : ℕ) : ℝ := sSup {c | IsPachConstant d c}

end PachSelectionConstant
