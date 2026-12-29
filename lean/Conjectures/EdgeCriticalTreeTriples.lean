import Conjectures.EdgeCriticalTreeTriples.EdgeBound
import Conjectures.EdgeCriticalTreeTriples.Exact
import Conjectures.EdgeCriticalTreeTriples.ForestLemma
import Conjectures.EdgeCriticalTreeTriples.GraphExample

/-!
# Triple expansions of trees with a critical edge

Lean formalization of `results/edge-critical-tree-triples`.  The expansion `T³` of a graph `T`
puts one private vertex on every edge (`expansionEdge`), `T^△` is the graph formed by the
triangles on these triples (`triangleExpansion`), `τ` is Mathlib's `SimpleGraph.vertexCoverNum`,
`σ` is `crosscutNum`, and a critical edge (`IsCriticalEdge`) is one whose deletion lowers `σ`.
The maxima are `exTriples n T` over triple systems on `Fin n` and `exTriangles n T` over graphs
on `Fin n`.

`PROOF.md`, for the tree `doubleBroom`, a path with three edges and five more leaves at each end:

* `edgeCritical_question_false`: `τ = σ = 3`, the tree has a critical edge, and the extremal number
  exceeds `C(n,3) - C(n-2,3)` for every `n ≥ 21`;
* `exTriples_doubleBroom_lower`: the excess is at least `3 (n - 20)` for every `n ≥ 21`.

`EXACT.md`:

* `exTriples_doubleBroom_eq`: for all large `n` the extremal number is `n² - 41`, the extremal
  systems are exactly the systems `exactSystem`, and any two of them are isomorphic.

`STABILITY.md`, for a tree with `τ = σ = t + 1` and `t ≥ 1`:

* `repeated_forest` and `shadow_bound`: the two general lemmas;
* `triple_stability` and `triangle_stability`: the two stability statements;
* `exTriples_formula` and `exTriangles_formula`: if there is a critical edge, both extremal numbers
  are eventually quadratic in `n`, the second with a constant term depending on the parity of `n`;
* `exTriples_sub_cover` and `exTriangles_sub_cover`: under the same hypotheses the cover
  constructions are optimal up to `O(n)`;
* `linear_excess_doubleBroom`: for the double broom both differences are at least linear in `n`,
  for every `n ≥ 21`;
* `linear_order_doubleBroom`: for large `n` they are also at most linear.

There are no unproved hypotheses: no published theorem is assumed.  The thresholds for `n` in the
statements for large `n` are not explicit.
-/

namespace EdgeCriticalTreeTriples

open Finset

/-- **Both errors have exactly linear order for the double broom.** For all large `n` each
extremal number exceeds its cover construction by at least `n` and at most `C n`. -/
theorem linear_order_doubleBroom :
    ∃ C n₀ : ℕ, ∀ n, n₀ ≤ n →
      (coverTriples n 2 + n ≤ exTriples n doubleBroom ∧
        exTriples n doubleBroom ≤ coverTriples n 2 + C * n) ∧
      coverTriangles n 2 + n ≤ exTriangles n doubleBroom ∧
        exTriangles n doubleBroom ≤ coverTriangles n 2 + C * n := by
  have hτ : doubleBroom.vertexCoverNum = (2 + 1 : ℕ) := by
    rw [vertexCoverNum_doubleBroom]; rfl
  have hσ : crosscutNum doubleBroom = (2 + 1 : ℕ) := by
    rw [crosscutNum_doubleBroom]; rfl
  have he : ∃ e, IsCriticalEdge doubleBroom e := ⟨_, isCriticalEdge_doubleBroom⟩
  obtain ⟨C₁, n₁, h₁⟩ := exTriples_sub_cover doubleBroom_isTree (by norm_num) hτ hσ he
  obtain ⟨C₂, n₂, h₂⟩ := exTriangles_sub_cover doubleBroom_isTree (by norm_num) hτ hσ he
  refine ⟨C₁ + C₂, n₁ + n₂ + 47, fun n hn => ?_⟩
  obtain ⟨-, a⟩ := h₁ n (by omega)
  obtain ⟨-, b⟩ := h₂ n (by omega)
  obtain ⟨c, d⟩ := linear_excess_doubleBroom n (by omega)
  rw [Nat.add_mul]
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- For all large `n` the excess over the value `C(n,3) - C(n-2,3)` proposed in the question is
exactly `4 n - 45`. -/
theorem exTriples_doubleBroom_excess :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      exTriples n doubleBroom = n.choose 3 - (n - 2).choose 3 + (4 * n - 45) := by
  obtain ⟨n₀, h⟩ := exTriples_doubleBroom_eq
  refine ⟨n₀ + 12, fun n hn => ?_⟩
  rw [(h n (by omega)).1, choose_three_sub _ (by omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 12 ≤ n by omega)
  rw [show m + 12 - 2 = m + 10 by omega, show (m + 12) ^ 2 = m ^ 2 + 24 * m + 144 by ring,
    show (m + 10) ^ 2 = m ^ 2 + 20 * m + 100 by ring]
  omega

end EdgeCriticalTreeTriples
