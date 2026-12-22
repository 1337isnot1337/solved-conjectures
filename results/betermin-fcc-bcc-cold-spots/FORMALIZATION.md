# Lean formalization of the FCC/BCC cold-spot theorem

The [Lean source](../../lean/Conjectures/BeterminColdSpots.lean) proves the complete Result of the [written proof](PROOF.md): for every $`n\ge3`$, every $`\alpha\gt0`$ and both $`L=D_n`$ and $`L=D_n^*`$, the global minimizers of $`\sum_{v\in L}e^{-\alpha\|v-z\|^2}`$ over $`z\in\mathbb R^n`$ are exactly the deep holes of $`L`$. No step is assumed. In dimension three the lattices are FCC and BCC.

**Credit for part of this theorem.** Yu Li and Qihang Wang, *Universal cold spots of checkerboard lattices*, Zenodo, registered 22 October 2026, [doi:10.5281/zenodo.23567522](https://doi.org/10.5281/zenodo.23567522), proved earlier that the deep holes of $`D_n`$ are exactly the Gaussian minimizers at every positive scale for every $`n\ge4`$. Priority for that case belongs to their note, and it should be cited for it. Their abstract does not cover dimension three or the dual lattices.

## Main theorem

**Lean excerpt**

```lean
theorem universal_cold_spots (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a) (z : Coordinates n) :
    (ColdSpot (checkerboard n) a z ↔ DeepHole (checkerboard n) z) ∧
    (ColdSpot (dualCheckerboard n) a z ↔ DeepHole (dualCheckerboard n) z)
```

All names are in the namespace `BeterminColdSpots`. The definitions model the following objects.

- `Coordinates n` is the type of real coordinate vectors of length $`n`$.
- `checkerboard n` is $`D_n`$, the integer vectors with even coordinate sum. `dualCheckerboard n` is $`\mathbb Z^n\cup((1/2)^n+\mathbb Z^n)`$. The theorem `mem_dualCheckerboard_iff` proves that this is the dual lattice, the set of points with integer inner product with every point of `checkerboard n`.
- `distanceSquared` is the squared Euclidean distance, and `gaussianSum L a z` is the infinite sum of `exp (-a * distanceSquared x z)` over the points `x` of `L`.
- `ColdSpot L a z` says that `z` is a global minimizer of `gaussianSum L a`.
- `distanceToLatticeSquared L z` is the infimum of the squared distances from `z` to the points of `L`, and `DeepHole L z` says that `z` maximizes it.

## Explicit lists of the minimizers

Each theorem is an equivalence for every scale $`\alpha\gt0`$ and every point $`z`$.

| Theorem | Lattice | Minimizers |
| --- | --- | --- |
| `coldSpot_dualCheckerboard_even` | $`D_n^*`$, $`n\ge2`$ even | all coordinates in $`\tfrac12\mathbb Z`$, exactly half of them integers |
| `coldSpot_dualCheckerboard_odd` | $`D_n^*`$, $`n`$ odd | exactly one coordinate in $`\tfrac14+\tfrac12\mathbb Z`$, $`(n-1)/2`$ integers and $`(n-1)/2`$ coordinates in $`\tfrac12+\mathbb Z`$ |
| `coldSpot_checkerboard_three` | $`D_3`$ | integer points with odd coordinate sum |
| `coldSpot_checkerboard_four` | $`D_4`$ | integer points with odd coordinate sum, and points with all coordinates in $`\tfrac12+\mathbb Z`$ |
| `coldSpot_checkerboard_ge_five` | $`D_n`$, $`n\ge5`$ | points with all coordinates in $`\tfrac12+\mathbb Z`$ |

The theorems `deepHole_checkerboard_iff` (for $`n\ge3`$) and `deepHole_dualCheckerboard_iff` (for every $`n`$) give the same lists for the deep holes, through the predicates `CheckerboardHole` and `DualCheckerboardHole`.

## Proof route

The Lean proof differs from the written one in several steps.

- Poisson summation for the shifted Gaussian comes from Mathlib. The product formula for the one-dimensional Gaussian sum is proved from a finite Jacobi triple product (`finite_jacobi`) by letting the number of factors tend to infinity (`jacobi_limit`). The value of the constant is not computed, only that it is positive.
- For $`D_n^*`$ the concavity and covariance argument is replaced by an elementary one. With $`x_i=\cos2\pi z_i`$ each factor of the product formula satisfies $`(1+bx)(1+by)=1+b(x+y)+b^2xy`$. Moving two entries of $`(-1,1)`$ apart with fixed sum lowers $`xy`$, so it lowers both products in the Gaussian sum. Hence at most one $`x_i`$ of a minimizer differs from $`\pm1`$.
- For $`D_n`$ the quartic identity (`quartic_identity`) comes from rotating pairs of summation indices (`theta_rotation`). Four coordinates are treated with the Cauchy-Schwarz inequality, further coordinates by induction, and dimension three by adding a fourth coordinate equal to zero. Hölder's inequality with $`n`$ factors is not used.

The lemma that a sum over integer tuples of a product is the product of the sums is copied from [`GawronUlasPartitionSeries.lean`](../../lean/Conjectures/GawronUlasPartitionSeries.lean) in this package, where it is private.

## Not covered

The Lean source works with the unscaled lattices above. It does not state the consequences in section 3 of the written proof: the transfer to the covolume-one realizations, the correction of the printed BCC representative, and the extension to positive mixtures of Gaussians. Like the written proof, it does not optimize over lattice shapes.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
