# Lean formalization of the maximum number of isosceles triangles

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3742) with Claude Opus 5.6.

The main module is [ErdosPurdyIsoscelesTriangles.lean](../../lean/Conjectures/ErdosPurdyIsoscelesTriangles.lean), with supporting modules in [ErdosPurdyIsoscelesTriangles](../../lean/Conjectures/ErdosPurdyIsoscelesTriangles). All names below are in the namespace `ErdosPurdyIsoscelesTriangles`. The formalization proves the theorems of the [three-dimensional proof](PROOF.md) and of the [companion for every fixed dimension at least three](DIMENSIONS.md). It assumes no published theorem, and the weighted graph inequality of Motzkin–Straus type is proved in the form needed.

## Definitions

`Site d` is `EuclideanSpace ℝ (Fin d)` and point sets are values of `Finset (Site d)`. `triangleCount S` counts the three-element subsets of `S` that are not collinear and contain a point equidistant from the other two. An equilateral triangle therefore counts once, and a collinear triple formed by two points and their midpoint does not count. `equalSidesCount S` drops the noncollinearity condition, so it counts those midpoint triples as well. `maxTriangles d n` and `maxEqualSides d n` are the suprema of these counts over all sets of `n` points. `maxTriangles_isGreatest` and `maxEqualSides_isGreatest` show that they are attained when $`d\ge1`$.

`J`, `T`, `B` and `B₀` are the integer-valued functions

```math
J(m)=m+\left\lfloor\frac m2\right\rfloor,\qquad
T(c)=c\left\lfloor\frac{c-1}{2}\right\rfloor-\frac{2c}{3}\mathbf 1_{c\equiv3\pmod6},
```

```math
B(c)=\binom c3-T(c),\qquad B_0(c)=B(c)+\mathbf 1_{c\equiv2\pmod6}.
```

`oddLoss c m` is the expression minimized in the odd-dimensional formula below, and `alpha p` is $`2p^2/(2p^2+1)`$.

## The maximum

Each statement holds for all $`n`$ beyond some threshold depending on the dimension. The threshold is existential.

- `three_dimensions`: `maxTriangles 3 n` is the greatest value of $`m\binom c2+cJ(m)+T(c)`$ over nonnegative integers with $`c+m=n`$.
- `even_dimensions`: for $`p\ge2`$, `maxTriangles (2 * p) n` is $`\binom n3-L`$, where $`L`$ is the least value of $`\sum_iB_0(c_i)`$ over nonnegative integers $`c_1,\dots,c_p`$ with sum $`n-1`$.
- `odd_dimensions`: for $`p\ge1`$, `maxTriangles (2 * p + 1) n` is $`\binom n3-L`$, where $`L`$ is the least value of the following loss over nonnegative integers with $`s+m=n`$ and $`s=\sum_ic_i`$.

```math
\sum_{i=1}^pB(c_i)+\binom m3+s\left(\binom m2-J(m)\right)
```

## Maximizing and nearly maximizing sets

The $`o(1)`$ terms are stated with an arbitrary $`\varepsilon\gt0`$ and a threshold depending on $`\varepsilon`$ and the dimension.

- `three_dimensions_extremizers`: every sufficiently large maximizing set lies on a circle and the line through its center perpendicular to its plane. The center is absent. The circle has $`(2/3+o(1))n`$ points and the line $`(1/3+o(1))n`$.
- `even_extremizers`: the set contains the common center, and every other point lies on one of $`p`$ circles of one radius about it in mutually orthogonal planes. Each circle has $`(1/p+o(1))n`$ points.
- `odd_extremizers`: the set lies on $`p`$ such circles and the line through the center perpendicular to all the planes. The center is absent. Each circle has $`(\alpha/p+o(1))n`$ points and the line $`(1-\alpha+o(1))n`$.
- `even_extremizer_sizes`, `odd_extremizer_sizes`: for large $`n`$ the numbers of points of a maximizing set on its circles, and on the line in odd dimension, form a minimizing tuple of the formula.
- `three_dimensions_stability`: for every $`\varepsilon\gt0`$ there are $`\eta\gt0`$ and a threshold such that a larger set with at least $`(2/27-\eta)n^3`$ triangles has a circle and axis containing $`2n/3`$ and $`n/3`$ points, each up to $`\varepsilon n`$. This is the sequence statement of the written theorem in quantitative form.
- `even_stability`, `odd_stability`: the analogous concentration in the other dimensions. In even dimension the circles may have different radii, but among any three circles two have equal radii. The hypotheses use `equalSidesCount`, which is at least `triangleCount`, so both counting conventions are covered.

## Limits and the bounded search

- `even_limit`, `odd_limit`: the maximum divided by $`\binom n3`$ tends to $`1-1/p^2`$ and $`\alpha^2`$, respectively.
- `even_search_region`, `odd_search_region`: for large $`n`$ the circle sizes in every minimizing tuple differ by at most 2, which is stronger than the written bound 6. In odd dimension also $`|m-n/(2p^2+1)|\le6p+6`$.
- `even_quasipolynomial`, `odd_quasipolynomial`: for large $`n`$ the maximum is given by a rational polynomial in $`n`$ that depends only on the residue of $`n`$ modulo $`6p`$, respectively $`6(2p^2+1)`$.

## The local counts

These are in [LocalCounts.lean](../../lean/Conjectures/ErdosPurdyIsoscelesTriangles/LocalCounts.lean).

- `axialPairs_le`, `axialPairs_attained`: a point of a circle makes noncollinear isosceles triples with at most $`J(m)`$ pairs from $`m`$ points of the axis, and with at most $`J(m)-1`$ if the center is one of them. For $`m\ge4`$ one set avoiding the center attains $`J(m)`$ for every point of the circle.
- `circle_max`: the greatest count for $`c`$ points of a circle is $`T(c)`$, for every $`c\ge0`$.
- `regular_polygon_count`, `deleted_polygon_count`: the regular $`c`$-gon attains $`T(c)`$ unless $`6\mid c`$. If $`6\mid c`$ and $`c\gt0`$, the regular $`(c+1)`$-gon with one vertex deleted attains it.
- `circle_center_max`: for $`c\ge8`$ the greatest value of the count minus the number of antipodal pairs is $`T(c)-\mathbf 1_{c\equiv2\pmod6}`$.

## Counting midpoint triples

For `maxEqualSides` the following are proved.

- `even_dimensions_midpoints`: the even-dimensional formula holds with $`B`$ in place of $`B_0`$.
- `odd_dimensions_midpoints`: in odd dimension the maximum is strictly larger than the value of the formula in `odd_dimensions` for all large $`n`$.
- `even_extremizers_midpoints`, `odd_extremizers_midpoints`: maximizing sets have the same support and proportions. In odd dimension nothing is stated about the center.
- `even_limit_midpoints`, `odd_limit_midpoints`: the limiting fractions are unchanged.
- `alternative_support_max`: fix a finite set $`A`$ of $`m`$ heights on the line, in units of the radius, and circle sizes $`c_i`$. Over all choices of the circular sets the greatest count is $`\binom n3`$ minus the loss below. Here $`P(A)`$, `progressions A`, counts the nontrivial three-term arithmetic progressions in $`A`$ as unordered triples, and $`J_A`$, `heightPairs A`, counts the unordered pairs that are opposite or related by the predecessor map $`f(y)=(y-1/y)/2`$, $`y\ne0`$.

```math
\sum_iB(c_i)+\binom m3-P(A)+s\left(\binom m2-J_A\right)
```

## Scope

As in the written proofs, the thresholds are not explicit, the plane is not treated, and the exact odd-dimensional maximum with midpoint triples counted is not determined. The remark that two different radii also attain the even limiting fraction is not formalized, nor are the historical statements about earlier constructions.
