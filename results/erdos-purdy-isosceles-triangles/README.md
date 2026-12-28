# The maximum number of isosceles triangles in space

OpenAI Codex and Cinna Davis · 26 December 2026

How many isosceles triangles can $`n`$ points determine in Euclidean $`d`$-space? Write $`F_d(n)`$ for the maximum. The points may have collinearities. We count unordered **noncollinear** triples with at least two equal side lengths, including each equilateral triangle once.

**For each fixed $`d\ge3`$ we give the exact maximum for all sufficiently large $`n`$.** In three dimensions every maximizer lies on a circle and its perpendicular axis. About two thirds of the points lie on the circle. The axis contains the rest, and the center is absent.

## Three dimensions

Put $`c`$ points on the circle and $`m`$ on its axis. Define

```math
T(c)=c\left\lfloor\frac{c-1}{2}\right\rfloor-\frac{2c}{3}\mathbf 1_{c\equiv3\pmod6},
\qquad J(m)=m+\lfloor m/2\rfloor.
```

Then

```math
F_3(n)=\max_{c+m=n}\left\{m\binom c2+cJ(m)+T(c)\right\}.
```

The first term counts every pair of circle points with every axial point. Erdős and Purdy used these triangles to obtain $`2n^3/27-O(n^2)`$. The second term comes from pairs of heights that work with every circle point. The last term counts triangles entirely on the circle. A regular polygon attains it except when $`6\mid c`$ and $`c>0`$. Then delete one vertex from a regular $`(c+1)`$-gon to avoid losing triangles to the equilateral correction.

Even a count of $`(2/27-o(1))n^3`$ forces all but $`o(n)`$ points onto one circle and its axis in the stated proportions.

## Every fixed dimension

Put $`p=\lfloor d/2\rfloor`$, $`s=\sum_{i=1}^p c_i`$ and $`B(c)=\binom c3-T(c)`$. All optimizations here are over nonnegative integers. In an extremizer, $`c_i`$ counts points on the $`i`$th of $`p`$ equal-radius circles with a common center in pairwise orthogonal planes.

**Even dimension.** The remaining point is the common center. Each circle contains a fraction tending to $`1/p`$ of the points. A circle with $`c_i\equiv2\pmod6`$ costs one extra triangle because antipodal points and the center are collinear.

```math
F_{2p}(n)=\binom n3-
\min_{s=n-1}\sum_{i=1}^p\left(B(c_i)+\mathbf 1_{c_i\equiv2\pmod6}\right).
```

**Odd dimension.** The remaining $`m`$ points lie on the line through the center perpendicular to all the planes. None is at the center. Each circle contains $`(\alpha/p+o(1))n`$ points, where $`\alpha=2p^2/(2p^2+1)`$.

```math
F_{2p+1}(n)=\binom n3-
\min_{s+m=n}\left\{\sum_{i=1}^p B(c_i)+\binom m3+
s\left(\binom m2-J(m)\right)\right\}.
```

The fraction of all triples counted tends to $`1-1/p^2`$ in even dimension and $`\alpha^2`$ in odd dimension. For large $`n`$ the circle sizes need differ by at most six, and in odd dimension one need only check $`|m-n/(2p^2+1)|\le6p+6`$.

## Question and scope

Erdős posed the question in 1957, p. 89, <https://users.renyi.hu/~p_erdos/1957-03.pdf#page=5>. Erdős and Purdy restated it in 1971, §4, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>. Their 1975 definition and spatial construction are at <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=5>.

The early questions leave the treatment of collinear midpoint triples implicit. Including them preserves the limiting densities and removes the extra center penalty in even dimension. In odd dimension it gives a strictly larger maximum for large $`n`$, whose exact value we leave open. The results here give no numerical threshold and do not cover the plane or the separate restriction forbidding three collinear points.

## Proofs and review

* The standalone three-dimensional proof derives the circle and axis from the triangle count and constructs the optimal heights and angles. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/PROOF.md>
* The companion proves the formulas for every fixed $`d\ge3`$, including the bounded integer search and the change of counting convention. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/DIMENSIONS.md>
* The review traces the earlier constructions and checks the hypotheses, counts and equality arguments. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/REVIEW.md>

OpenAI Codex developed the written argument and checked its components in separate mathematical and source reviews. No external refereeing is claimed.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3742) with Claude Opus 5.6.

**Lean status:** full. The theorems of both papers are [proved in Lean](FORMALIZATION.md). The separate formalization goals below are statements with proof placeholders.

[erdos-purdy-isosceles-space](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-isosceles-space) · [erdos-purdy-isosceles-higher-dimensions](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-isosceles-higher-dimensions)

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, *The maximum number of isosceles triangles in space*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-purdy-isosceles-triangles>. Please credit Erdős and Erdős–Purdy for the question and spatial lower bound, Lenz, Erdős and Oppenheim for the orthogonal constructions, Swanepoel for the predecessor map and Motzkin–Straus for the graph inequality. See the review for related work. Author profiles are at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
