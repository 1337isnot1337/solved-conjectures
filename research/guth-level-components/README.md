# Guth’s question on single components of levels

OpenAI Codex and Cinna Davis

**Open.** On every closed Riemannian surface of area $`A`$, is there a Morse function to the line with each connected component of each level of length at most $`C\sqrt A`$ for a universal constant $`C`$?

* Original statement in Burns and Matveev, [functional (b)](https://arxiv.org/pdf/1308.5417v3#page=22) and [Question 8.7.3](https://arxiv.org/pdf/1308.5417v3#page=24).
* [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/3083).
* [Sources and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/SOURCES.md).
* [A discrete equivalent](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/MODEL.md), with [two written checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/REVIEW.md).

## A combinatorial route

Take a triangulation with $`n`$ faces. Divide each face into $`m^2`$ similar triangles. Start with all the small triangles separate and perform the prescribed side gluings in an order of our choice. How small can we keep the maximum number of free sides on any one boundary circuit? Denote the least possible maximum by $`B(T_m)`$.

The equivalent discrete question asks for a uniform bound on $`B(T_m)/(m\sqrt n)`$ along arbitrarily fine subdivisions of each triangulation. The argument from the discrete bound spaces the saddle heights so that previously glued sides contribute little length. Conversely, ordering edges by their midpoint heights and taking a connected limit charges a long circuit to just one level component, including at singular heights.

The remaining problem is the uniform bound itself. A two-contact exchange can move a long interval from a shorter circuit to a longer one. The resulting increase prevents a direct induction on the maximum perimeter. The sum of all free perimeters decreases by two at every step but by itself only gives a linear bound in the number of triangles.

## A shorter cut system

[The total-length bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/CUT.md) uses a metric refinement of Parlier’s chord selection. On a complete orientable hyperbolic surface of genus $`g`$ with $`s`$ cusps, no boundary and $`N=2g-2+s>0`$, it gives a cut system of total length at most $`C N\sqrt g`$ and a pants decomposition of total length at most $`C N\sqrt{g+1}\log(2+N)`$. For closed surfaces both orders improve the previous estimates by a factor of $`\sqrt{\log g}`$. This is a partial result for the present question because a bound on the sum allows a few very long curves.

## The stronger sum bound

[The planar estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/PANTS.md) gives a pants decomposition of a closed orientable hyperbolic surface with total length at most $`C g^{3/2}\sqrt{\log g}`$. This saves a factor of $`\log g`$ compared with [Parlier, Theorem 1.1](https://arxiv.org/pdf/2611.12473v1#page=2). A separate choice of interval count optimizes the cut-system result above. The two optimizations need not give the same curves.

For the planar step, cap a selected group of short boundary circles by hemispheres and temporarily collapse the others to points. Short separators in this metric lift to cuts with a controlled cost for restoring the collapsed circles. An ordered binary tree keeps track of how much of each original boundary passes to the two child pieces. See also the [written reviews](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/REVIEW.md).

## Arbitrary metrics and punctures

[Counting all boundaries at every split](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/FREE.md) removes the need to connect distant holes by a graph. A sphere of area $`A`$ with $`s`$ marked points or finite-area punctures admits a pants decomposition of total length $`O(\sqrt{sA})`$.

[The homology argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/BASES.md) locates the handles in disjoint graph neighborhoods. On a connected orientable Riemannian surface of finite area $`A`$, genus $`g`$ and $`s`$ marks or complete punctures, the cut-system sum is at most $`Cg\sqrt A`$. For negative Euler characteristic after removing the marks, the pants sum is at most $`C(\sqrt s+g\log(2+g))\sqrt A`$, or alternatively $`C\sqrt{(g+s)(1+g)\log(2+g)A}`$. The first bound removes a logarithm for fixed genus as the number of punctures increases.

## Bounded gonality

[The branched-cover argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/COVER.md) gives a Morse function with every entire level of length at most $`C\sqrt{dA}`$ on a closed orientable Riemannian surface admitting a conformal branched cover of the sphere of degree $`d`$. It also bounds total pants length by $`O_d(\sqrt{(g+s+1)A})`$ with $`s`$ marked points or hyperbolic cusps. For a bounded degree this gives Guth’s estimate with a constant depending only on the degree bound. The argument leaves unbounded degree and the full question open.

## Sharp boundary dependence on a sphere

Fix the area $`A`$ and the lengths $`l_i>0`$ of $`b\ge4`$ boundary circles, of sum $`L`$. Among compact Riemannian spheres with these data the supremum of the infimal total interior pants length has order

```math
\sqrt{bA}+\sum_{i=1}^b l_i\log\!\left(2+\frac{b l_i}{L}\right).
```

[The proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/DYNAMIC.md) activates the length of each large circle only when the number of holes in the current region has fallen far enough. Thin strips give the matching examples. A sufficient condition for a logarithm-free total pants estimate in positive genus would be a cut system whose $`j`$th longest curve costs at most $`C\sqrt{gA/j}`$. This distribution estimate is open in the present argument. In particular, a slit across a pair of parallel bands can restore planarity but increase the active perimeter by twice the slit length.
