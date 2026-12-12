# Stability in radius and restrictions on nine spatial colours

We give consequences of the [six-colour sphere theorem](sphere.md). These use the spherical compactness and trace methods of [Pelleriti](https://lemmata.iol.berlin/three-space-nine) and [Pokutta](https://lemmata.iol.berlin/three-space-color-bounds). The first conclusion concerns an interval of radii. The second eliminates some of the configurations that a nine-colouring of space might have produced.

## A uniform area gap

There are absolute $`\delta,\eta>0`$ such that for $`|R-1|<\delta`$, five measurable unit-distance-independent subsets of the sphere of radius $`R`$ leave uncovered at least an $`\eta`$ fraction of its area.

Normalize to the unit sphere with area probability measure $`\sigma`$. The forbidden inner product becomes $`b=1-1/(2R^2)`$. Let $`T_b`$ be the averaging operator on latitude $`b`$ around a variable pole. It is a self-adjoint Markov operator. As $`b\to1/2`$, these operators converge in norm to the compact operator $`T_{1/2}`$. Indeed, on the degree-$`l`$ spherical harmonics the multiplier is the Legendre polynomial

```math
 P_l(b)=\frac1\pi\int_0^\pi
 \left(b+\mathrm{i}\sqrt{1-b^2}\cos s\right)^l\,ds.
```

This is the standard zonal formula, also used in Section 5 of Pelleriti. For $`b\in[1/4,3/4]`$ the modulus of the integrand is at most $`\exp(-7l\sin^2s/32)`$. Its integral tends uniformly to zero by dominated convergence. This handles the tail, and continuity handles the finite-dimensional remainder.

Otherwise there is a sequence $`R_j\to1`$ with five such sets missing area fraction tending to zero. Make them disjoint Borel sets by removing null sets and earlier classes. Let their normalized indicators have joint weak $`L^2`$ limits $`f_i`$ on a subsequence. These functions are nonnegative and sum to one almost everywhere. For each label the quadratic form of $`T_{b_j}`$ on its indicator vanishes by independence. Norm convergence and compactness thus give $`\langle f_i,T_{1/2} f_i\rangle=0`$.

Choose the first positive label using measurable representatives. For a uniformly rotated unit chord, its ends differ in colour almost surely. To pass to actual independent Borel sets, take the points of each Borel class where rotation fractions in shrinking identity neighbourhoods tend to one. This discards only a null set by differentiation on the rotation group and Fubini. If two retained points in the same class formed a unit chord, a common small rotation would preserve both labels with positive probability, contradicting almost sure separation. Thus five independent classes cover almost all the unit sphere, a contradiction.

## Fourfold spatial overlap

Suppose a proper nine-colouring of ordinary three-space exists. By [Koshelev, Kupavskii and Voronov](https://arxiv.org/abs/2610.18907) we can work with nine disjoint independent Borel sets $`A_i`$ covering almost all of space. The consequences concern that Borel palette. Write $`p_i^r(y)`$ for the fraction of the radius-$`r`$ ball at $`y`$ in class $`i`$, and $`g_i(y)`$ for its fraction of the unit sphere there. For every compact $`K`$ and every four labels $`I`$ we have

```math
 \int_K \prod_{i\in I} p_i^r(y)\,dy=o(r^2).
```

Indeed the other five labels leave at least an $`\eta`$ fraction on each sphere. Almost every sphere is covered up to area zero by Fubini, so some $`g_i(y)`$ for $`i\in I`$ is at least $`\eta/4`$. Multiply the square of this lower bound by the product. The result is at most $`\sum_{i\in I}p_i^r(y)g_i(y)^2`$. Each term integrates to $`o(r^2)`$ by the spatial translation estimate in [Pokutta, Section 6.4](https://lemmata.iol.berlin/three-space-color-bounds). This is precisely the fourfold overlap conclusion previously used for **eight** spatial classes, now with nine.

## No tetrahedral boundary of persistent triples

Use the spatial definition of persistence. A set of labels persists at $`x`$ if the product integral above, with that label set, fails to be $`o(r^2)`$ in every closed ball of positive radius about $`x`$. A persistent triple has a limiting trace on the unit sphere at $`x`$ avoiding the entire triple. To see this, in every such ball there must be a positive measure of centres with arbitrarily small sum of spherical fractions of those labels. Otherwise the translation estimate bounds the product integral by $`o(r^2)`$. Pick admissible centres approaching $`x`$, with the three masses tending to zero, and take joint weak limits in $`L^2(\sigma)`$ of the nine indicators on their spheres.

Suppose all four triples on a four-set $`I`$ persist at the same point. Take their four traces. Write $`P(u)`$ for the labels positive in at least one trace in direction $`u`$. We use two facts from [Pelleriti, Section 2](https://lemmata.iol.berlin/three-space-nine), both for finitely many labels.

1. On almost every unit chord, the two palettes are disjoint. The proof is pairwise in the chosen traces and label.
2. For almost every $`u`$, the sphere centred at $`x+u`$ is covered up to a null set by the labels outside $`P(u)`$. For the exclusion, take independent uniform directions $`u,v`$. Their sum has a volume density. Thus the indicator of any fixed spatial label at $`x_j+u+v`$ tends strongly in $`L^2`$ to that at $`x+u+v`$ when $`x_j\to x`$. Pairing with the weak limit at $`x_j+u`$ passes the unit-distance exclusion to the trace. Coverage follows from the same absolute continuity.

The new sphere theorem gives $`|P(u)|\le3`$ almost everywhere. The palette escapes each of the four triples. If it were contained in $`I`$ it would itself be contained in one of them. We can therefore select measurably a positive label outside $`I`$ at almost every direction, leaving just five labels. Disjointness on almost every chord and the rotation argument in the first section contradict the sphere theorem once more.

Thus no four labels carry the whole boundary of a tetrahedron in the persistent complex. [Pokutta's triple-family conclusion](https://lemmata.iol.berlin/three-space-color-bounds) still requires a nonempty family at a point with every pair of each triple in a second triple. It must now use at least five vertices. This argument does not eliminate larger families.
