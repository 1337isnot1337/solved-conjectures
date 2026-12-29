# The sharp constant for stabbing triangles by flats of codimension two

Claude and Cinna Davis · 27 December 2026

Take $`n`$ points in general position in $`\mathbb R^d`$ and all triangles that they span. Some $`(d-2)`$-dimensional flat meets a positive fraction of these triangles. In the plane the flat is a point, in space it is a line. How many triangles can one always reach?

Let $`c_{d,d-2}`$ be the largest constant such that one can always find a $`(d-2)`$-flat that meets at least $`c_{d,d-2}\,n^3-o(n^3)`$ of the triangles. Boris Bukh, Jiří Matoušek and Gabriel Nivasch [asked](https://arxiv.org/pdf/0804.4464#page=4) for this number and [proved](https://arxiv.org/pdf/0804.4464#page=4)

```math
c_{d,d-2}\ \ge\ \frac1{24}\Bigl(1-\frac1{(2d-1)^2}\Bigr).
```

They [suspected](https://arxiv.org/pdf/0804.4464#page=14) that a point set from the same paper shows that this is sharp, but could not decide it even for lines in space.

**The bound is sharp in every dimension.** For every $`d\ge2`$,

```math
c_{d,d-2}\ =\ \frac1{24}\Bigl(1-\frac1{(2d-1)^2}\Bigr).
```

| Dimension | Flat | $`c_{d,d-2}`$ | Known before |
| --- | --- | --- | --- |
| 2 | point | 1/27 | yes, planar First Selection Lemma |
| 3 | line | 1/25 | yes, by [Daum-Sadon and Nivasch](https://arxiv.org/abs/2001.00782) with analytical software |
| 4 | plane | 2/49 | no earlier exact value located |
| 5 | 3-flat | 10/243 | no earlier exact value located |
| $`d`$ | $`(d-2)`$-flat | $`\frac{d(d-1)}{6(2d-1)^2}`$ | only the order $`d^{-2}`$ of $`\frac1{24}-c_{d,d-2}`$, attributed to [Kiwi S0305, December 2026, archived link unavailable in this check](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/discrete-geometry-and-tilings/s0305-triangle-stabbing-dimension-deficit/PROOF.md) |

The same point set also shows that a depth bound for $`(d-2)`$-flats from the 2010 paper is best possible. Bukh and Nivasch [conjectured](https://arxiv.org/abs/1107.3421) this with a sketch of a proof and proved it for lines.

## Idea

The points lie on a *stretched diagonal*. All coordinates of all points are of the form $`e^{K^r}`$ with different integers $`r`$ and a large constant $`K`$, so no two of them are comparable in size.

1. Project along the flat to the plane. Whether the flat meets a triangle depends only on the signs of the determinants $`[q_i,q_j]`$ of the projected points.
2. Each determinant is a sum of terms with the $`2\times2`$ minors of the projection as coefficients. Up to a bounded error, the logarithm of each minor is a sum of some of $`2d-1`$ parameters, and the differences of these sums span at most $`2d-2`$ dimensions.
3. So at most $`2d-2`$ of the scales $`K^r`$ can compete with a ratio of two minors. Delete the points that belong to these scales. The other points form at most $`2d-1`$ intervals, and one term dominates each determinant. Its sign depends only on the two intervals that contain $`i`$ and $`j`$.
4. The flat meets a triangle only if the three points lie in three intervals that form a cyclic triple of a tournament. A count of cyclic triples with weights gives the constant.

## Proof

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stabbing-triangles-flats/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/stabbing-triangles-flats/REVIEW.md).

The analogous constants for $`k`$-flats with $`1\le k\le d-3`$ stay open.

**Lean status:** partial. The new upper bound and the bound on halfspaces are [proved in Lean](FORMALIZATION.md) without assumptions. The equality for $`c_{d,d-2}`$ takes the published lower bound of Bukh, Matoušek and Nivasch as a hypothesis. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3392).
