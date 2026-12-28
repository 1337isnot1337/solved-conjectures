# Lean proof for nonempty compact perfect subsets of the line

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3729) with Claude Opus 5.6.

The theorem of the [written proof](PROOF.md) is proved in Lean 4 with Mathlib in full, without assumed results. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Sources: [main file](../../lean/Conjectures/CompactPerfectSetSquare.lean), [cells and the contradiction](../../lean/Conjectures/CompactPerfectSetSquare/Cells.lean), [self-consistent measures](../../lean/Conjectures/CompactPerfectSetSquare/SelfConsistent.lean), [smooth fixed point theorem](../../lean/Conjectures/CompactPerfectSetSquare/SmoothFixedPoint.lean). All names below are in the namespace `CompactPerfectSetSquare`.

## Statements

**The theorem.** Let $`P`$ be a compact set with at least two points in a finite-dimensional real normed space $`E`$, and let $`h:P\to E\times E`$ satisfy condition (1) of the written proof at every point of $`P`$. Then $`P\times P\not\subset h(P)`$.

**Lean excerpt**

```lean
theorem not_prod_subset_range {P : Set E} (hP : IsCompact P) (hP2 : P.Nontrivial) {h : P → E × E}
    (hh : ∀ t : P, limsup (fun s : P ↦ ENNReal.ofReal (‖h s - h t‖ / ‖(s : E) - t‖)) (𝓝[≠] t) < ∞) :
    ¬ P ×ˢ P ⊆ range h
```

The limit superior is taken over the points $`s\ne t`$ of $`P`$, with values in $`[0,\infty]`$. The space `E` can be the Euclidean space of any dimension, so this contains the written statement. The norm of `E × E` is the maximum norm; condition (1) does not depend on the choice of norm. The theorem `not_prod_subset_range_of_eventually` has the same conclusion under the equivalent hypothesis that for every $`t`$ there is a constant $`C`$ with $`|h(s)-h(t)|\le C|s-t|`$ for all $`s\in P`$ near $`t`$.

**Differentiable maps.** The same conclusion holds for a map which is differentiable within $`P`$ at every point of $`P`$.

**Lean excerpt**

```lean
theorem not_prod_subset_image_of_differentiableOn {P : Set E} (hP : IsCompact P)
    (hP2 : P.Nontrivial) {h : E → E × E} (hh : DifferentiableOn ℝ h P) :
    ¬ P ×ˢ P ⊆ h '' P
```

**The question of Ciesielski and Jasinski.** There is no nonempty compact perfect $`P\subset\mathbb R`$ with a map from $`P`$ onto $`P\times P`$ whose two coordinates have a finite derivative along $`P`$ at every point of $`P`$.

**Lean excerpt**

```lean
theorem no_compact_perfect_square :
    ¬ ∃ (P : Set ℝ) (f g : P → ℝ), P.Nonempty ∧ IsCompact P ∧ Perfect P ∧
      (∀ t : P, ∃ a, Tendsto (fun s : P ↦ (f s - f t) / ((s : ℝ) - t)) (𝓝[≠] t) (𝓝 a)) ∧
      (∀ t : P, ∃ a, Tendsto (fun s : P ↦ (g s - g t) / ((s : ℝ) - t)) (𝓝[≠] t) (𝓝 a)) ∧
      range (fun t ↦ (f t, g t)) = P ×ˢ P
```

Mathlib's `Perfect` means closed and without isolated points, so the empty set is perfect and has to be excluded.

**Continuity is not enough.** `cantorSet_continuous_square` proves that the Cantor set is a nonempty compact perfect set with a continuous map onto its square. `nonempty_cantorSet_homeomorph_prod` gives a homeomorphism of the Cantor set with its square, and `exists_continuous_range_eq_prod` gives a continuous map onto the square for every totally disconnected compact perfect subset of the line.

## Differences from the written proof

- Mathlib has no fixed point theorem of Kakutani, Fan and Glicksberg. `exists_selfConsistent` constructs the measure of Lemma 1 from discrete measures: for finitely many states the problem is a fixed point problem for a quadratic map of a simplex, and a limit in the compact space of probability measures gives the measure. The fixed point theorem for continuously differentiable maps of a simplex, `exists_fixedPoint_probSimplex`, is proved from the volume argument of Milnor and Rogers.
- The self-consistent measure is constructed on the compact set $`h^{-1}(P\times P)`$ and regarded as a measure on $`P`$.
- For countable $`P`$, finite or infinite, the Cantor–Bendixson argument is replaced by the argument of the uncountable case. The measure $`\mu`$ is half the sum of two point masses, the atoms of $`\nu`$ then have mass at most $`1/64`$, and the points of $`P`$ take the place of the small cubes.
- Bad pairs of cells are counted with a constant $`K=32R`$, where $`R`$ is the number of neighbouring pairs of cubes. The distances in $`E`$ are compared with those in coordinates, which changes this number but not the argument.

## Not covered

The remark that every totally disconnected compact perfect subset of the line is homeomorphic to its square is proved as a homeomorphism only for the Cantor set. For a general such set only a continuous map onto the square is constructed. The result of Ciesielski and Jasinski on unbounded closed perfect sets, which the written proof cites to show that compactness cannot be dropped, is not formalized. The compact perfect sets with a map onto themselves that has derivative 0 at every point, which the landing page mentions as background, are not constructed here either. The theorem uses none of these.
