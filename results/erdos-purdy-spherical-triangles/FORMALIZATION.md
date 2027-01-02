# Lean formalization of the spherical triangle count

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the partial Lean proof in [#4026](https://github.com/1337isnot1337/solved-conjectures/pull/4026) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/PROOF.md).

The Lean development proves the bound of the [written theorem](PROOF.md) from explicit hypotheses. One hypothesis is a published theorem. The others are steps of the written proof that have not been formalized. The upper bound $`O_\epsilon(n^{12/7+\epsilon})`$ is therefore only partially verified in Lean. The quadratic bound and both examples are proved without hypotheses.

All names below are in the namespace `ErdosPurdySphericalTriangles`. The main file is [ErdosPurdySphericalTriangles.lean](../../lean/Conjectures/ErdosPurdySphericalTriangles.lean), and the other files are in the folder of the same name.

## The statement

A site is a point of Euclidean three-space. `triangleCount P a b c` is the number of three-element subsets of the finite set `P` whose chord lengths are, in some order, proportional to `a, b, c`. `IsTriangle a b c` consists of the three strict triangle inequalities.

**Lean excerpt**

```lean
def MainStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (o : Site) (r : ℝ), 0 < r →
    ∀ P : Finset Site, (∀ p ∈ P, dist p o = r) →
      ∀ a b c : ℝ, IsTriangle a b c →
        (triangleCount P a b c : ℝ) ≤ C * (P.card : ℝ) ^ ((12 : ℝ) / 7 + ε)
```

The constant depends only on `ε`. It is chosen before the sphere, the sites and the shape.

## The conditional theorem

`main_of_pieces` proves `MainStatement` from six hypotheses.

* `SemialgebraicZarankiewicz` is Theorem 1.1 (1) of Fox, Pach, Sheffer, Suk and Zahl, *A semi-algebraic version of Zarankiewicz's problem*, for planar point sets. This is the published theorem used in Section 1.
* `BadCurveStatement` is the outcome of Sections 4 and 5. Outside boundedly many dot products, the bad set of a pair is covered by boundedly many curves and boundedly many further sites. The curves that occur for infinitely many partners on both sides are circles of boundedly many heights, and their exceptional sites lie on few latitudes.
* `PairClassStatement` is the partition of the sites in Section 6 into classes of size $`O(n/M)`$ for which every shared site meets $`O(M)`$ ordered pairs of classes.
* `LineStatement` is the finiteness assertion in the proof of (6). Boundedly many good inputs have their relative matrices on one affine line with a direction of rank one.
* `PreimageStatement` is the bound in Section 3 for the full-rank preimages of the four-output map.
* `PartitionStatement` is the partition step of Sections 6 and 7.1, including the boundary bound (8).

`main_of_inputs` is the same theorem with the last three hypotheses replaced by `GoodIncidenceStatement`, the incidence bound of Section 7. `goodIncidence_of_pieces` derives that bound from the three. `seven_fourths` takes $`\epsilon=1/28`$ in `MainStatement` and gives the exponent $`7/4`$.

## Proved without hypotheses

* `quadratic_bound` gives at most $`2n^2`$ similar triangles on a sphere of any positive radius.
* `lower_bound` gives, for every $`n\ge5`$, a set of $`n`$ sites of the unit sphere with at least $`n^{4/3}/160`$ triangles of sides $`2,\sqrt2,\sqrt2`$. `grid_card` and `grid_count` give $`5m^3`$ sites with at least $`m^4`$ triangles.
* `planar_quadratic` gives $`9m^2`$ sites of a plane with at least $`m^4`$ equilateral triangles.

These results cover the following steps of the written proof.

* **Section 1.** `no_k33` shows that three sites have at most two common partners at a fixed dot product. `fixedDotBound_of_zarankiewicz` derives the fixed-dot-product bound from the published theorem.
* **Section 2.** `exists_labels` gives the labels with non-right angles at $`x`$ and $`z`$. `tri_iff_formula` is formula (2). `Strict.wvec_eq_wmap` shows that the map used to define the bad inputs is the vector $`W`$ of the completion, with the sign of the determinant. `Strict.unique_x`, `Strict.unique_y` and `Strict.unique_z` are the uniqueness statements. `formula_three` is (3) in the form that $`W`$ has derivative $`\lambda a`$ along the corresponding curve. `meridian_derivatives` computes the two derivatives in $`\theta`$, and `formula_four` shows that the two matrices in (4) are inverse to each other and that $`H`$ has determinant $`\mu`$. `diffMatrix_det` computes the determinant of the actual differential in orthonormal frames.
* **Section 3.** `relAt_det` shows that the relative matrix has determinant one in frames of equal orientation. `kernel_iff` is the linear algebra of the kernel criterion for $`\Phi`$, stated for the matrices in the kernel equations. The derivative of $`\Phi`$ itself is not formalized. `rank_one_line` and `list_bound` prove the linear algebra and the count (6), given a bound for each line of rank-one direction.
* **Section 4.** `test_eq_zero`, `second_quadratic_zero`, `second_quadratic_zero'` and `test_zero_right` are the linear algebra of the test (7). A common nonzero zero of the two quadratics, condition (5), or a first derivative that is not injective makes the corresponding determinant vanish. `example_matrix`, `example_phi`, `exists_curved` and `example_test` carry out the matrix calculation of Section 4.2 for every $`0 \lt \mu \lt 4`$.
* **Section 7.** `weak_bound` is property 1, from `LineStatement` and `PreimageStatement`. `recursion_levels` and `recursion_bound` are the recursion of Section 7.2.
* **Section 8.** `latitude_cost` is the cubic argument with the explicit bound $`8n`$. `removal_cost`, `pairs_lower`, `bad_entries` and `strict_bound` carry out the removal, inequality (9), the count of bad entries and the balance of exponents. `dependent_bound` counts the dependent triples. Most of these take the fixed-dot-product bound or the earlier inputs as hypotheses.

## Not covered

* The theorem of Fox, Pach, Sheffer, Suk and Zahl is assumed.
* The continuation argument of Section 4.3, the dimension count that follows it, and all of Section 5 are assumed through `BadCurveStatement`.
* The polynomial partitions, sign-condition bounds and pullbacks of Section 6 are assumed through `PairClassStatement` and `PartitionStatement`. Property 2 and the proof of (8) in Section 7.1 are assumed with the latter.
* The two uniform finiteness statements in Section 3 are assumed.
* The test (7) and the example of Section 4.2 are proved as statements about explicit matrices and coefficients. They are not connected in Lean to the sets `Bad` or to `relMatrix`, and the conditional theorem does not use them.
* In (4) the second column of the differential, which comes from rotating the frame, is not derived separately. The determinant used later is proved by `diffMatrix_det`.
* The open question about the sharp exponent is not addressed.
