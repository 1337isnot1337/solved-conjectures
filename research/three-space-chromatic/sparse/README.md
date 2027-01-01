# Monochromatic forests and robust finite tests

Consider nine colours in three dimensions or thirteen in four. Join all pairs of points at distance one.

* **Measurable colour classes.** A single colour contains an induced tree with as many children at every vertex as there are real numbers. One such tree contains every countable forest. There is a measurable set of roots of positive lower Banach density, taken over all colours. The [proof and exact density threshold](trees.md) treat the measurable version of [Axenovich, Liu and Sagdeev's Question 13](https://arxiv.org/pdf/2512.15516v3#page=21). Their question allows arbitrary colour classes.
* **Arbitrary colour classes, finite trees.** For any prescribed girth and degree, there are finite point sets in a fixed cube on which one colour contains an induced copy of every tree below the girth bound and up to that degree. This remains true with a fixed positive fraction of the points uncoloured. Even after simultaneous vertex and edge deletions within the budget below, these point sets require the full chromatic number of the ambient space.

Both applications use the written lower bounds of [ten](../ten.md) and [fourteen](../fourteen.md). The [finite proof](proof.md) combines a second sampling step with a choice of induced subgraph. The measurable proof uses spherical measure directly. The [verification record](audit.md) identifies the graph arguments checked in Lean and the external inputs. The exact chromatic numbers in dimensions three and four remain open.

## The finite tests

Fix $`n\ge2`$ and write $`K=\chi(\mathbb R^n)`$ for the chromatic number at distance one, with arbitrary colour classes. Put $`q=K-1`$. For $`k\ge1`$ let $`A_k`$ be the supremum of the upper Banach densities of domains admitting a proper partial $`k`$-colouring with measurable classes. Put $`D_k=1-A_k`$. In particular $`D_q\gt0`$ by [OpenAI, *Finite tests for Euclidean distance colorings*](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/intro.tex#L12-L58).

**Theorem.** For every $`\varepsilon\gt0`$ there are constants $`c,C,L\gt0`$ and an integer $`t_0`$ depending only on $`n,\varepsilon`$. For all integers $`t\ge t_0`$ and $`g\ge5`$ there is a nonempty finite $`P\subset[-L,L]^n`$. Write $`N=\lvert P\rvert`$, $`M=t^2(t+g)`$ and join **all** pairs of points of $`P`$ at distance one to form $`G`$.

**1. Colouring cost.** For every $`1\le k\le q`$ and every partial $`k`$-colouring, let $`h`$ count uncoloured vertices and $`b`$ count unordered monochromatic edges between coloured vertices. Then

```math
h+\frac{b}{t}\ \ge\ \max\{D_k-\varepsilon,D_q/2\}\,N .
```

For each $`k`$ some proper partial colouring has $`h\le D_k N`$. Thus the normalized minimum of this combined cost approximates $`D_k`$ within $`\varepsilon`$ simultaneously for all palettes.

**2. Degrees and cuts.** The graph has girth at least $`g`$ and

```math
\frac{t}{4q}\le\delta(G)\le\Delta(G)\le Ct .
```

Its vertex connectivity equals its minimum degree. Every minimum vertex cut isolates a vertex of minimum degree. Every minimum edge cut consists of the edges at such a vertex.

**3. Boundaries.** For each $`S\subseteq P`$ with $`1\le\lvert S\rvert\le N/2`$, write $`\partial S`$ for the vertices outside $`S`$ with a neighbour in $`S`$. Then

```math
\lvert\partial S\rvert\ge\frac{c}{M}\lvert S\rvert,\qquad
e(S,P\setminus S)\ge\frac{ct}{M}\lvert S\rvert .
```

Both estimates hold with $`1/(4q)`$ in place of $`c/M`$ when $`\lvert S\rvert\lt\lfloor t/(8q)\rfloor^2`$.

**4. Drawing.** There are at most $`\exp(CM)`$ vertices and at most $`CM`$ unoriented edge directions. The coordinates belong to a fixed finite tower of real quadratic extensions of $`\mathbb Q`$. Their coefficients in a fixed rational basis have numerators and denominators of at most $`CM`$ bits. Distinct points are separated by at least $`\exp(-CM)`$, and every nonunit distance differs from one by at least that amount.

In particular, with $`t`$ fixed the maximum degree is bounded independently of the girth and the size is at most exponential in $`g`$.

## Consequences in three and four dimensions

Take $`k=9`$ in dimension three or $`k=13`$ in dimension four. In both cases $`k\le q`$ by the spatial results. For each specified degree $`d`$ we can take $`t`$ large enough for the following conclusions. The allowed fraction of missing vertices is independent of $`d,g`$.

* **Mixed deletions.** Deleting $`u`$ vertices and $`v`$ arbitrary edges with $`u+v/t\lt D_qN/2`$ leaves chromatic number exactly $`K`$. A proper $`q`$-colouring of the remainder would have at most $`v`$ conflicts on the original graph after leaving the deleted vertices blank. Restriction of an ambient colouring supplies the upper bound.
* **Induced trees.** Whenever $`h+dN/t\lt D_qN/2`$, a single colour contains induced copies of all trees of order less than $`g`$ and maximum degree at most $`d`$. Indeed the graph of monochromatic edges has more than $`dN`$ edges. Repeatedly removing vertices of degree at most $`d`$ cannot empty it. A remaining component has one colour and minimum degree greater than $`d`$. Grow each tree from a root, adding one leaf at a time. An extra edge would make a cycle on fewer than $`g`$ points. See the [formal tree argument](SparseTrees.lean).
* **Many copies.** For example, take $`d/t\le D_q/8`$ and colour all points. For each fixed tree in this range, find and discard copies until they cover at least $`D_qN/4`$ points. Before that threshold the preceding strict inequality still holds. The copies are vertex-disjoint and their colours may differ.

More generally, for any fixed finite tree $`T`$ with an edge and any $`k\ge1`$, the infimum over nonempty finite tests of the largest fraction admitting a partial $`k`$-colouring with no monochromatic induced $`T`$ is exactly $`A_k`$. One may require arbitrarily large girth and minimum degree and the connectivity in part 2. A proper partial colouring gives the lower bound. For an arbitrary nonempty finite test, average the number of its translated points in a properly coloured domain over translates in large cubes approaching the domain's upper Banach density. Each fixed displacement changes the average fraction by a vanishing boundary error, so the best proper fraction on the test is at least $`A_k`$. For the upper bound take $`g\gt\lvert V(T)\rvert`$. The tree argument with $`D_k-\varepsilon`$ in place of $`D_q/2`$ bounds the fraction by $`A_k+\varepsilon+\Delta(T)/t`$. Let $`t`$ grow and $`\varepsilon`$ decrease. For $`k\ge K`$ both optimal fractions are one. The constants controlling the drawings may depend on the accuracy.

The unrestricted existence of a monochromatic induced finite tree below $`K`$ is earlier work by [Axenovich, Liu and Sagdeev, Theorem 1.5(1)](https://arxiv.org/pdf/2512.15516v3#page=4). Here the same finite induced graph supports the quantitative conclusions above. No explicit point list, numerical value for $`D_q`$ or new numerical bound on $`K`$ is asserted.
