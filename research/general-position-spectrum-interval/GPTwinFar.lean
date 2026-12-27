import GPDegreeFar
import GPTwinOuter
import GPTwinRotation

/-!
# A clique with two attachment vertices and no admissible detour

The two outer cliques give the same terminal cases as for a degree-two
vertex. The required reordering leaves the whole middle clique in place.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
  {X : Finset V} {p q : V} {t : ℕ}

theorem far_impossible (m : MissingDegree U t) (path : GapPath U t r X p q)
    (none : ∀ ⦃s : V → ℕ⦄ ⦃Y : Finset V⦄ ⦃u v z w : V⦄, GapPath U t s Y u v →
      ¬ Admissible U t s u v z w) : False := by
  obtain ⟨i, lo, ip, fit, cl, stop, dl, sep⟩ := outer_ends m path none
  refine terminal_contacts m path.ord lo fit cl stop dl sep ?_
  intro a y ra ry w z h wc zc hc aw az edge wh zh
  obtain ⟨s, step, sa, sw, sz⟩ := reorder_front m path (show r a + 1 = r y by omega)
    (by omega) (by rwa [ra]) w z h (by omega) (by omega) (by omega) aw az edge wh zh
  obtain ⟨_, lo', _, fit', cl', _, dl', sep'⟩ := outer_ends m step none
  exact early_gap m step.ord lo' fit' cl' dl' sep' sa sw sz az

end GPInterval.Rank.Pair.Gap
