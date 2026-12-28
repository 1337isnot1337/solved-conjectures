import Conjectures.KrooNonsymmetricBodies.Examples

/-!
# Homogeneous approximation on convex bodies that are not symmetric

A compact set `S` in `ℝ ^ d` has the homogeneous approximation property if every continuous function
on `S` is a uniform limit of sums `h n + g n`, as `n → ∞`, where `h n` and `g n` are real
homogeneous polynomials of degrees `n` and `n + 1`. A. Kroó, *Homogeneous polynomial
approximation on convex and star like domains*, Dolomites Research Notes on Approximation 16 (2023),
Section 5, asked for a convex body that is not symmetric about the origin and whose boundary has the property (Problem 7),
for one whose boundary does not have it (Problem 8), and which balls `B(a, 1)` with `a ≠ 0` have it
(Problem 9). This module answers the three questions and proves all theorems of
`results/kroo-nonsymmetric-bodies/PROOF.md`.

* `unitBall_hasHomogeneousApproximation_iff` (Theorem 1): the boundary of `B(a, 1)` has the property
  if and only if `|a| ≠ 1`. `ellipsoid_hasHomogeneousApproximation_iff` is the corresponding
  statement for ellipsoids, and `hasHomogeneousApproximation_of_quadric` for compact subsets of
  quadrics.
* `polytope_not_isPairLimit_one` and `polytope_not_hasHomogeneousApproximation` (Theorem 2): for a
  convex polytope `K ≠ -K` with the origin in its interior, in dimension `d ≥ 2`, the constant `1`
  is not a limit, even along a sequence of degrees that tends to infinity.
* `isSmoothHypersurfaceNear` (Theorem 3): if the boundary of a convex body `K` with the origin in
  its interior has the property, then it is a `C^∞` hypersurface near every boundary point `v` with
  `-v ∉ K`.
* `proposition_four` (Proposition 4), and the stronger `limit_eq_zero_of_mem_face`.
* `triangle_not_hasHomogeneousApproximation` and `halfBall_not_hasHomogeneousApproximation`: the
  examples in the written proof.
* `kroo_problem_seven`, `kroo_problem_eight` and `kroo_problem_nine`: the answers to the questions.
-/

open Filter Topology Set

namespace KrooNonsymmetricBodies

/-- Problem 7: in every dimension `d ≥ 1` there is a convex body that is not symmetric about the
origin and whose boundary has the homogeneous approximation property. -/
theorem kroo_problem_seven {d : ℕ} (hd : 1 ≤ d) : ∃ K : Set (Fin d → ℝ), Convex ℝ K ∧ IsCompact K ∧
    (interior K).Nonempty ∧ -K ≠ K ∧ HasHomogeneousApproximation (frontier K) := by
  set a : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 2
  have ha : ‖a‖ = 2 := by simp [a]
  exact ⟨unitBall a, convex_unitBall a, isCompact_unitBall a, interior_unitBall_nonempty a,
    neg_unitBall_ne (norm_ne_zero_iff.1 (by rw [ha]; norm_num)),
    (unitBall_hasHomogeneousApproximation_iff a).2 (by rw [ha]; norm_num)⟩

/-- Problem 8: in every dimension `d ≥ 2` there is a convex body with the origin in its interior
that is not symmetric about the origin and whose boundary does not have the homogeneous
approximation property. -/
theorem kroo_problem_eight {d : ℕ} (hd : 2 ≤ d) : ∃ K : Set (Fin d → ℝ), Convex ℝ K ∧ IsCompact K ∧
    0 ∈ interior K ∧ -K ≠ K ∧ ¬ HasHomogeneousApproximation (frontier K) := by
  have hs : (univ.pi fun _ : Fin d ↦ ({-1, 2} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ Set.toFinite _
  have h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ (univ.pi fun _ ↦ ({-1, 2} : Set ℝ))) := by
    rw [convexHull_boxVertices]; exact zero_mem_interior_box
  have hne : -convexHull ℝ (univ.pi fun _ : Fin d ↦ ({-1, 2} : Set ℝ)) ≠
      convexHull ℝ (univ.pi fun _ ↦ ({-1, 2} : Set ℝ)) := by
    rw [convexHull_boxVertices]; exact neg_box_ne (by omega)
  exact ⟨_, convex_convexHull ℝ _, hs.isCompact_convexHull (𝕜 := ℝ), h0, hne,
    polytope_not_hasHomogeneousApproximation hd hs h0 hne⟩

/-- Problem 9: every ball `B(a, 1)` with `a ≠ 0` is a convex body that is not symmetric about the
origin, and its boundary has the homogeneous approximation property if and only if `|a| ≠ 1`. -/
theorem kroo_problem_nine {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    -unitBall a ≠ unitBall a ∧
      (HasHomogeneousApproximation (frontier (unitBall a)) ↔ ‖a‖ ≠ 1) :=
  ⟨neg_unitBall_ne ha, unitBall_hasHomogeneousApproximation_iff a⟩

end KrooNonsymmetricBodies
