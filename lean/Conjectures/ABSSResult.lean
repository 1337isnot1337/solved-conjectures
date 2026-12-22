import Conjectures.ABSSScheduled
import Conjectures.ABSSReadySolve
import Conjectures.ABSSReadyMatrix
import Conjectures.ABSSOuterResult

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

open Equiv Real Filter SimpleGraph

/-- One grouped argument at every order, allowing either side to be
triangle-free. The degree of the row graph is the scale parameter. -/
theorem nibble : Nibble :=
  nibble_of_windows (fun a room => a.matrix room) (fun a room => a.solve room)

/-- The Allen–Böttcher–Skokan–Sudakov triangle-free packing question.
The bound holds at every order, including when the larger-degree
graph is the triangle-free one. -/
theorem packing : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F H : SimpleGraph V) (D d : ℕ),
    1 ≤ D → 1 ≤ d → F.maxDegree ≤ D → H.maxDegree ≤ d → F.CliqueFree 3 →
    C*D*d/log (2+(min D d : ℕ)) ≤ Fintype.card V →
    ∃ f : Perm V, ∀ ⦃x y⦄, F.Adj x y → ¬ H.Adj (f x) (f y) :=
  all_orders nibble

theorem explicit_packing : ∀ᶠ d : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F H : SimpleGraph V),
    F.CliqueFree 3 → 2*d^5 ≤ Fintype.card V → F.maxDegree ≤ d →
    (H.maxDegree:ℝ) ≤ ((10:ℝ)^13)⁻¹*log d/d*Fintype.card V →
    ∃ f : Perm V, ∀ ⦃x y⦄, F.Adj x y → ¬ H.Adj (f x) (f y) :=
  large_order nibble

theorem embedding : ∀ᶠ d : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F H : SimpleGraph V),
    F.CliqueFree 3 → 2*d^5 ≤ Fintype.card V → F.maxDegree ≤ d →
    (1-((10:ℝ)^13)⁻¹*log d/d)*Fintype.card V ≤ (H.minDegree:ℝ) →
    ∃ f : Perm V, ∀ ⦃x y⦄, F.Adj x y → H.Adj (f x) (f y) :=
  dense_host nibble

end
end ABSS
