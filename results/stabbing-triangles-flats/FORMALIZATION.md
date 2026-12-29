# Lean formalization of the triangle-stabbing bound

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3784) with Claude Opus 5.6.

The Lean proof covers the point set of the [written proof](PROOF.md) with both of its bounds: the upper bound of Theorem 1 on the number of triangles that a $`(d-2)`$-flat can meet, and Theorem 2 on halfspaces. These parts have no hypothesis. The equality $`c_{d,d-2}=\frac1{24}\bigl(1-(2d-1)^{-2}\bigr)`$ in Theorem 1 also needs the lower bound of Bukh, Matoušek and Nivasch. That bound is a published theorem. It is not proved in Lean and appears as an explicit hypothesis, so the formalization is partial.

Source: [main file](../../lean/Conjectures/StabbingTrianglesFlats.lean), with the modules [Minors](../../lean/Conjectures/StabbingTrianglesFlats/Minors.lean), [Scales](../../lean/Conjectures/StabbingTrianglesFlats/Scales.lean), [Signs](../../lean/Conjectures/StabbingTrianglesFlats/Signs.lean), [Count](../../lean/Conjectures/StabbingTrianglesFlats/Count.lean) and [Diagonal](../../lean/Conjectures/StabbingTrianglesFlats/Diagonal.lean). All names below are in the namespace `StabbingTrianglesFlats`.

## Statements

**`exists_points`.** For every $`d\ge2`$ and every $`n\ge0`$ there is one set $`S`$ of $`n`$ points in general position in $`\mathbb R^d`$ with two properties. Every $`(d-2)`$-flat meets at most

```math
\frac{n^3}{24}\Bigl(1-\frac1{(2d-1)^2}\Bigr)+(d-1)\,n^2
```

of the closed triangles spanned by $`S`$. Every $`(d-2)`$-flat lies in a closed halfspace that contains at most $`\frac{d-1}{2d-1}\,n+2d-1`$ points of $`S`$.

**Lean excerpt**

```lean
theorem exists_points (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    ∃ S : Finset (Fin d → ℝ), S.card = n ∧ GeneralPosition S ∧
      (∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat (d - 2) F →
        (stabbed S F : ℝ) ≤
          (n : ℝ) ^ 3 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2) + ((d : ℝ) - 1) * (n : ℝ) ^ 2) ∧
      ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat (d - 2) F →
        ∃ (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (r : ℝ), f ≠ 0 ∧ (∀ x ∈ F, r ≤ f x) ∧
          ((S.filter fun x => r ≤ f x).card : ℝ) ≤
            ((d : ℝ) - 1) / (2 * (d : ℝ) - 1) * n + (2 * (d : ℝ) - 1)
```

**`admissible_le`** and **`stabbingConstant_le`.** For every $`d\ge2`$, every admissible constant, and hence $`c_{d,d-2}`$, is at most $`\frac1{24}\bigl(1-(2d-1)^{-2}\bigr)`$. There is no hypothesis besides $`d\ge2`$.

**`isGreatest_admissible`** and **`stabbingConstant_eq`.** If `BukhMatousekNivaschLowerBound` holds, then for every $`d\ge2`$ this value is the largest admissible constant and equals $`c_{d,d-2}`$. For a single $`d`$ the lower bound for this $`d`$ is enough (`stabbingConstant_eq_of_admissible`).

**Lean excerpt**

```lean
theorem stabbingConstant_eq (hBMN : BukhMatousekNivaschLowerBound) (d : ℕ) (hd : 2 ≤ d) :
    stabbingConstant d = 1 / 24 * (1 - 1 / (2 * (d : ℝ) - 1) ^ 2)
```

## Definitions

- `GeneralPosition S`: every subset of at most $`d+1`$ points of $`S`$ is affinely independent.
- `IsFlat k F`: $`F`$ is a nonempty affine subspace whose direction has dimension $`k`$.
- `stabbed S F`: the number of three-element subsets of $`S`$ whose convex hull meets $`F`$.
- `Admissible d c`: there is a function $`g(n)=o(n^3)`$ such that every set of $`n`$ points in general position in $`\mathbb R^d`$ admits a $`(d-2)`$-flat that meets at least $`c\,n^3-g(n)`$ triangles.
- `stabbingConstant d`: the supremum of the admissible constants. By `isLUB_stabbingConstant` it is a genuine least upper bound for $`d\ge2`$.
- `BukhMatousekNivaschLowerBound`: for every $`d\ge2`$ the constant $`\frac1{24}\bigl(1-(2d-1)^{-2}\bigr)`$ is admissible. It follows (`lowerBound_of_quadratic_error`) from Theorem 1.6 of [Bukh, Matoušek and Nivasch](https://arxiv.org/abs/0804.4464), which is stated for arbitrary finite sets and with the error $`O(n^2)`$.

## Differences from the written proof

The argument is the same, with these changes.

- The constant $`K`$ is a power $`A^N`$ with $`N=(d+1)^4+3`$, and the shift $`\theta`$ of Section 3 is chosen among finitely many residues modulo $`N`$ by the pigeonhole principle.
- General position follows from diagonal dominance of a rescaled matrix instead of the expansion of the determinant.
- Projections with a vanishing minor are handled by one small perturbation instead of a sequence.
- The cyclic triples are counted by a sum over ordered triples of points with signs $`\pm1`$ and $`0`$, which gives the same bound $`\frac{m^3}{24}\bigl(1-\frac1{M^2}\bigr)`$.

## Not covered

The lower bound of Bukh, Matoušek and Nivasch is assumed, as stated above. The remarks in Section 6 of the written proof, the matching lower bound for the halfspace depth in Theorem 2 and the constants for flats of other dimensions are not formalized.

The proofs contain no `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
