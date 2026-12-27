# Guth’s question on level lengths and pants decompositions

OpenAI Codex and Cinna Davis

**Partial result on an open problem.** Guth asks whether every closed Riemannian surface of area $`A`$ admits a Morse function to the line such that **each connected component of every level** has length at most $`C\sqrt A`$, with $`C`$ independent of topology and metric. See Burns and Matveev, [§8.7(b)](https://arxiv.org/pdf/1308.5417v3#page=22) and [Question 8.7.3](https://arxiv.org/pdf/1308.5417v3#page=24).

The answer is positive with a constant depending only on an upper bound for the gonality of an orientable surface. We also obtain a combinatorial equivalent of the unrestricted question, improve the total-length bounds for cut systems and pants decompositions, and determine the worst planar total length up to absolute constants for prescribed boundary lengths. The universal component bound remains open.

## Morse functions

* [The discrete problem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/MODEL.md) asks for an order of the side gluings of a triangulation with few unglued sides on every boundary circuit. The uniform square-root bound on arbitrarily fine subdivisions is equivalent to Guth’s question, for both orientability types. The proof includes critical levels.
* [The branched-cover argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/COVER.md) gives an upper bound of $`C\sqrt{dA}`$ on the length of an entire level on a closed orientable surface admitting a meromorphic function of degree $`d`$. A prescribed finite set of points can be made local extrema. The least possible degree is called the gonality. It can grow with genus.

## Total length

A cut system on a surface of genus $`g`$ is a collection of $`g`$ disjoint simple closed curves whose complement is connected and planar. A pants decomposition cuts a surface into spheres with three holes. We count interior curves once.

For a closed orientable surface of genus $`g\ge2`$ the [Riemannian bounds](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/BASES.md) are $`O(g\sqrt A)`$ for a cut system and $`O(g\sqrt{A\log g})`$ for a pants decomposition. In the hyperbolic metric they become

```math
O(g^{3/2})\qquad\text{and}\qquad
O(g^{3/2}\sqrt{\log g}).
```

These save factors $`\sqrt{\log g}`$ and $`\log g`$ respectively compared with [Parlier, Theorems 1.2 and 1.1](https://arxiv.org/pdf/2611.12473v1#page=2). The two constructions may use different cuts. Bounds on the sum still permit a few very long cuffs.

The proofs proceed in three steps.

1. [Choosing bands by endpoint distances](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/CUT.md) gives either two alternating bands with short connecting intervals or a large nonalternating family.
2. [The two-color planar estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/PANTS.md) accounts separately for large boundary circles and newly introduced lengths. [Counting all circles](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/FREE.md) then removes the need for a connected graph joining the holes.
3. [Locating handles in graph neighborhoods](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/BASES.md) applies the estimates without a curvature hypothesis. In particular the total pants length for fixed genus and $`s`$ punctures is $`O_g(\sqrt{sA})`$ as $`s`$ grows, improving [Balacheff, Parlier and Sabourau, Theorem 1.6](https://arxiv.org/pdf/1011.2962#page=4) by a logarithm. The same order holds relative to marked points.

## Prescribed planar boundary lengths

For $`b\ge4`$ holes, fix the area $`A`$ and boundary lengths $`l_i>0`$ with sum $`L`$. The [sharp planar estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/DYNAMIC.md) gives the following order for the supremum over metrics of the infimal total pants length.

```math
\sqrt{bA}+\sum_{i=1}^b l_i\log\!\left(2+\frac{b l_i}{L}\right).
```

The second term has order $`L`$ for equal perimeters but can have order $`L\log b`$ when one boundary carries half the total length. The examples use thin strips. The upper bound changes which circles count toward the area as the number of holes decreases.

## Verification

The arguments have received [independent written checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/REVIEW.md) within the project. They are not formalized in Lean. The [sources and bounded prior search](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/SOURCES.md) record the earlier results and the limits of the search. [The tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3083) retains the unrestricted question.
