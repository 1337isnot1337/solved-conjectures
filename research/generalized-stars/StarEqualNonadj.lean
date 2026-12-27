import StarEqualLow
import StarEqualNonadjCount

/-!
# A nonadjacent pair of high points

If all high points were pairwise adjacent, the low-point reduction
would leave four high points and at most two host triples meeting
them once. The high incidence count excludes this case.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {E H : Finset (Finset A)} {V : Finset A}

theorem not_all_adj (s : Setup E H V) (ten : V.card = 10) (count : E.card = 16)
    (light : ∀ x ∈ V, linkDegree E {x} ≤ 7)
    (high : ∀ x ∈ V, 7 ≤ linkDegree E {x} → linkDegree H {x} = 11 ∧ (nbr E x).card = 6)
    (adj : ∀ x ∈ V, linkDegree E {x} = 7 → ∀ y ∈ V, linkDegree E {y} = 7 →
      y ≠ x → y ∈ nbr E x) : False := by
  obtain ⟨B, sub, four, large, low, few⟩ := low_reduction s ten count light high adj
  exact four_adjacent_impossible s ten count sub four large low few
    (fun x hx => (high x (sub hx) (large x hx).ge).2)
    (fun x hx y hy => adj x (sub hx) (large x hx) y (sub hy) (large y hy))

/-- Two distinct points of degree seven occur together in no member. -/
theorem exists_nonadj (s : Setup E H V) (ten : V.card = 10) (count : E.card = 16)
    (light : ∀ x ∈ V, linkDegree E {x} ≤ 7)
    (high : ∀ x ∈ V, 7 ≤ linkDegree E {x} → linkDegree H {x} = 11 ∧ (nbr E x).card = 6) :
    ∃ x ∈ V, ∃ y ∈ V, linkDegree E {x} = 7 ∧ linkDegree E {y} = 7 ∧
      y ≠ x ∧ y ∉ nbr E x := by
  by_contra none
  refine not_all_adj s ten count light high ?_
  intro x hx dx y hy dy ne
  by_contra out
  exact none ⟨x, hx, y, hy, dx, dy, ne, out⟩

end Stars.Eleven.Light
