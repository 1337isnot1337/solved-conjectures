# Lean proof of the criterion for limit shapes

The [theorem](PROOF.md) and the [stronger approximation statement](PROOF.md#a-stronger-approximation-statement) are proved in full, with no assumed external theorem. The shape theorem and Harris’s bound for the bond threshold are proved too.

- `isLimitShape_iff`: a nonempty compact convex set $`B`$ is a limit shape if and only if there is a $`j\ge3`$ such that for every $`r\ge1`$ some polygon in the list `polygons j r` has support values within the factors $`1\pm2^{-r}`$ of those of $`B`$, in all nonzero integer directions of sup norm at most $`r`$.
- `class_iff` and `exists_failed_test`: the same criterion for one fixed $`j`$ describes the shapes of the class $`K_j`$. A set outside the class fails a finite test.
- `exists_near_polygon`: for every law in $`K_j`$, with limit shape $`B`$, some listed polygon $`P`$ satisfies $`(1-2^{-r})B\subseteq P\subseteq(1+2^{-r})B`$.
- `exists_near_law`: every listed polygon satisfies these inclusions for a law in $`K_j`$ on finitely many rational numbers with rational masses.
- `exists_near_eventually`: near each law of $`K_j`$ one polygon satisfies them for all laws of $`K_j`$. This is the continuity of the shape.

**Lean excerpt**

```lean
theorem isLimitShape_iff {B : Set Plane} (hne : B.Nonempty) (hB : IsCompact B)
    (hconv : Convex ℝ B) : IsLimitShape B ↔
      ∃ j : ℕ, 3 ≤ j ∧ ∀ r : ℕ, 1 ≤ r → ∃ P ∈ polygons j r, ∀ u : ℤ × ℤ, u ≠ 0 →
        |u.1| ≤ r → |u.2| ≤ r →
          (1 - (1 / 2) ^ r) * supportFun B (toPlane u) ≤ supportFun (polygon P) (toPlane u) ∧
          supportFun (polygon P) (toPlane u) ≤ (1 + (1 / 2) ^ r) * supportFun B (toPlane u)
```

## Definitions

- `IsLimitShape B` says that some probability measure $`\nu`$ on $`[0,\infty)`$ has $`\nu(\{0\})\lt1/2`$, the minimum of four independent times has a finite second moment, and $`B`$ is the unit ball of the time constant of $`\nu`$.
- The time constant is a norm $`\mu`$ on the plane. For every lattice point $`z`$, the passage times satisfy $`T(0,nz)/n\to\mu(z)`$ almost surely (`IsTimeConstant`). `IsTimeConstant.unique` shows that a law has at most one such norm, and `exists_isTimeConstant` that each law of a class has one.
- `passageTime` is the infimum of the costs of all finite walks in the square lattice, for independent edge times with law $`\nu`$.
- `polygons j r` is a list of lists of rational points. It is an executable definition whose only inputs are the two integers. It runs a search, and `exists_stage` proves that the search stops. The lists are nonempty (`polygons_ne_nil`), but far too expensive to compute.

## Differences from the written proof

- The search runs through all certificates in one enumeration. A certificate contains the vertices of the polygon, rational constants, the scale of the tiles, and for each vertex finitely many paths and a cap. The written proof enumerates polygons and squares of growing size.
- The gauge of the polygon is replaced by its support values in the integer directions up to a size $`R`$ from the certificate. A numerical condition on $`R`$ makes this gauge accurate enough for the inclusions.
- The polygons need not be centrally symmetric.
- The upper test uses a minimum over finitely many paths instead of the passage time inside a square. The second moment is bounded with four disjoint detours around each edge of one path, instead of four disjoint paths between the endpoints.
- Lower tests become available through the shape theorem from the origin alone. The triangle inequality removes the need for other anchors.

## Reused Lean

The [modules in `FPPLimitShape`](../../lean/Conjectures/FPPLimitShape) are adapted from the [first-passage percolation project in Lean Pool](https://github.com/LeanPool/lean-pool/tree/255c9f3c82f134464a161d2385fe3f61f53b3318/LeanPool/FPPLimitShape) by Scott Armstrong, Ahmed Bou-Rabee and Justin Leder, under the [Apache 2.0 license](../../lean/LICENSE-lean-pool). The [notice](../../lean/NOTICE-lean-pool) gives the origin of each part. They supply the Cox–Durrett shape theorem for general laws, uniqueness of the norm, the moment bound for four disjoint paths and Harris’s bound. Most declarations that are not used here were removed. Each file states its source and its changes.

## Not covered

The [example on the ratio of support values](PROOF.md#5-a-geometric-consequence) and the remark on optimizing sums of support values are written proofs only.

## Modules

| Module | Content |
|---|---|
| [`LimitShapeCost`](../../lean/Conjectures/LimitShapeCost.lean), [`LimitShapeTest`](../../lean/Conjectures/LimitShapeTest.lean) | Costs of finitely many paths, laws of the weights, capped means and probabilities of low costs |
| [`LimitShapeQuantile`](../../lean/Conjectures/LimitShapeQuantile.lean), [`LimitShapeRound`](../../lean/Conjectures/LimitShapeRound.lean) | Rounding a law to a rational grid |
| [`LimitShapeFamily`](../../lean/Conjectures/LimitShapeFamily.lean) | The classes $`K_j`$ and their compactness |
| [`LimitShapeSearch`](../../lean/Conjectures/LimitShapeSearch.lean) | Finite tests, their rational form and termination of the search |
| [`LimitShapeChain`](../../lean/Conjectures/LimitShapeChain.lean), [`LimitShapeLower`](../../lean/Conjectures/LimitShapeLower.lean), [`LimitShapeLowerBound`](../../lean/Conjectures/LimitShapeLowerBound.lean) | Tiles, bad tiles and soundness of the lower test |
| [`LimitShapeUpper`](../../lean/Conjectures/LimitShapeUpper.lean) | Detours, the second moment and soundness of the upper test |
| [`LimitShapeCert`](../../lean/Conjectures/LimitShapeCert.lean) | Certificates and the gauge of a polygon |
| [`LimitShapeNorm`](../../lean/Conjectures/LimitShapeNorm.lean) | The time constant |
| [`LimitShapeAvail`](../../lean/Conjectures/LimitShapeAvail.lean) | Every law passes the tests at a large scale |
| [`LimitShapeSupport`](../../lean/Conjectures/LimitShapeSupport.lean) | Support functions, polygons and the two inclusions |
| [`LimitShapeMain`](../../lean/Conjectures/LimitShapeMain.lean) | The lists of polygons and the theorems |

## Check

```bash
(cd lean && lake exe cache get)
out=$(mktemp -d)
python3 scripts/verify_lean_target.py --root Conjectures.LimitShapeMain --out "$out/LimitShapeMain" --require LimitShapes.isLimitShape_iff --require LimitShapes.exists_near_polygon --require LimitShapes.exists_near_law
```

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
