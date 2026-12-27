# Total length for arbitrary orientable Riemannian surfaces

OpenAI Codex and Cinna Davis

Let $`X`$ be a connected orientable Riemannian surface of finite type, genus $`g`$ and finite area # Total length for arbitrary orientable Riemannian surfaces

OpenAI Codex and Cinna Davis

Let $`X`$ be a connected orientable Riemannian surface of finite type, genus $`g`$ A`$. First suppose it is closed with $`s`$ marked points, or complete with $`s`$ punctures and no boundary. Assume $`2g-2+s>0`$. All curves avoid the marks and pants are understood relative to them. A cut system is a set of $`g`$ disjoint simple closed curves with connected planar complement.

**Theorem.** There is a cut system of total length at most $`C g\sqrt A`$. There are pants decompositions with total length bounded by each of

```math
C\big(\sqrt{s}+g\log(2+g)\big)\sqrt A,\qquad
C\sqrt{(g+s)(1+g)\log(2+g)\, A}.
```

The constants are absolute. The constructions optimizing the different sums may differ. In particular, on a closed surface the pants bound is $`O(g\sqrt{A\log g})`$. For fixed genus and growing puncture count the first bound is $`O_g(\sqrt{sA})`$, improving the order in [Balacheff, Parlier and Sabourau, Theorems 1.6 and 6.10](https://arxiv.org/pdf/1011.2962#page=4). These are sum estimates. They do not settle [Guth’s question](https://arxiv.org/pdf/1308.5417v3#page=24) on single level components.

We prove also the compact version with $`s`$ smooth boundary circles of lengths $`l_i`$, using the same bounds with $`A`$ replaced by

```math
E=\operatorname{area}(X)+\sum_i l_i^2+\frac{(\sum_i l_i)^2}{1+g}.
```

Only interior pants curves count. This implies the versions above by cutting out arbitrarily small disks or trimming the ends along arbitrarily short circles as in [the planar estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/FREE.md#4-punctures), and absorbing small errors in the constant.

## 1. A graph carrying homology

Use homology over $`\mathbb F_2`$. Let $`Y`$ be a smooth closed connected orientable surface of genus $`h>0`$, area $`a`$, with every homologically nonzero closed curve of length at least $`\rho`$. There is a finite piecewise smooth embedded graph, possibly disconnected, mapping onto $`H_1(Y)`$ in homology and having length at most

```math
C(a/\rho+h\rho).
```

The net construction and the selection of independent cycles follow [Balacheff, Parlier and Sabourau, proof of Theorem 2.1](https://arxiv.org/pdf/1011.2962#page=8). We give an area argument at the points that need covering so as to keep the graph in the original metric.

Choose an embedded graph $`G`$ carrying this homology within additive $`\rho/1000`$ of the infimal length. Such graphs exist, for example from triangulations. Delete components whose entire image in homology vanishes. Any ball of radius less than $`\rho/2`$ has zero image in homology. Indeed subdivide a loop in the ball finely and join the division points to the center by shortest paths. The resulting small loops have lengths less than $`\rho`$ and sum to the given class.

Fix $`x\in G`$ and put $`u=\rho/100`$. Approximate distance to $`x`$ by a smooth function $`f`$ within $`u/10`$ with gradient at most two. Such approximations follow by smoothing in small nearly Euclidean charts with a partition of unity, taking the uniform errors small compared to the derivatives of the partition. For almost every $`t\in[2u,3u]`$, the component $`U`$ of $`\{f<t\}`$ containing $`x`$ has smooth boundary transverse to the graph and avoiding its vertices. We have

```math
B(x,u)\subset U\subset\overline U\subset B(x,4u).
```

The first inclusion follows along shortest radial paths. Every component of $`\partial U`$ is a homologically trivial simple circle in $`Y`$ and so separates. No component outside $`\overline U`$ can meet two such circles in its closure. Otherwise a path across that component and a return path in $`U`$ would make a loop crossing one of those separating circles exactly once.

Replace $`G\cap U`$ by $`\partial U`$. The resulting graph still carries homology. Split a loop of $`G`$ at boundary crossings. Each exterior interval can be closed by an arc of the single boundary circle it meets. The difference between the old class and the resulting sum is represented in $`\overline U`$ and vanishes. Loops entirely inside or outside cause no difficulty. As the component of $`G`$ through $`x`$ has nonzero image, it must exit $`U`$. Thus near-minimality gives

```math
\operatorname{length}(f^{-1}(t))\ \ge\
\operatorname{length}(\partial U)\ \ge\
\operatorname{length}(G\cap U)-\rho/1000\ \ge\ 9u/10 .
```

Coarea gives $`\operatorname{area}(B(x,4u))\ge c u^2`$ for an absolute $`c>0`$.

Take a maximal set of centers on $`G`$ separated by $`8u`$. The open balls of radius $`4u`$ are disjoint, so their number $`m`$ is $`O(a/\rho^2)`$. Form an abstract graph on these centers, joining pairs at distance at most $`17u`$ and mapping edges to shortest paths. It carries $`H_1(Y)`$. In fact subdivide each loop of $`G`$ into lengths at most $`u`$ and move the subdivision vertices to centers within $`8u`$. Each subarc with its two moving paths and its replacement edge makes a loop of length at most $`34u<\rho`$. An edge with coinciding centers is simply omitted.

In this abstract graph take a spanning forest and keep also $`2h`$ edges whose fundamental cycles map to a basis. The length of the retained paths is at most $`17u(m+2h)`$. Perturb them by arbitrarily little in general position and subdivide at crossings. The resulting embedded graph proves the assertion. In particular no bound on the number of overlapping larger balls was needed.

## 2. Localizing the handles

Return to the compact surface $`X`$. The case $`g=0`$ follows from the planar estimate with all boundaries blue. For $`g>0`$ put $`r=\sqrt{E/g}`$. While possible, cut along a smooth simple closed curve of length less than $`r`$ nonseparating in the current connected surface. Each cut decreases the genus by one. The sum of these lengths is at most $`gr`$, and the sum of squares of the lengths of all their boundary copies is at most $`2gr^2=2E`$.

Cap the boundary circles of the remaining surface $`T`$ with round hemispheres of matching circumferences, obtaining $`Y`$ of genus $`h\le g`$ and area at most $`C E`$. Any closed curve of nonzero homology in $`Y`$ has length at least $`r`$. If there were a shorter one, make it transverse to the rims and replace each cap passage by a shorter rim arc. The cap is a disk and the intrinsic distance between rim points equals that arc length. Push slightly off the rims into $`T`$ and resolve transverse intersections into simple curves of the same total homology, all still shorter than $`r`$. A component with nonzero class in $`Y`$ is nonseparating in $`T`$, a contradiction.

If $`h>0`$, smooth the continuous joined metric with distortion less than two, and apply §1 with $`\rho=r/2`$. Returning to the original metric gives a graph of length $`O(E/r+hr)=O(\sqrt{gE})`$. Arrange transversality with the finitely many rims. Keep just the part in $`T`$ and add all boundary circles. This still maps onto $`H_1(Y)`$, by replacing graph passages in caps with arcs on their rims. The total added length is at most

```math
\sum_i l_i+2gr\le C\sqrt{gE}.
```

Push this graph a little into the interior by an embedding of the surface shortening narrow collars in their transverse direction. This has bounded distortion and is isotopic to the inclusion. The graph still carries the homology of $`Y`$.

Take small disjoint closed regular neighborhoods $`N_i`$ of its connected components. Each has a connected cellular graph containing its boundary, of length $`M_i`$, with

```math
\sum_i M_i\le C\sqrt{gE}.
```

Indeed take the spine, the parallel boundary of the neighborhood and a short transverse bridge to the spine per boundary circle. The boundary follows the edges twice in total, up to arbitrarily small errors, and each annular region between spine and boundary opens to a disk upon adding its bridge. Isolated vertices may be dropped.

Write $`q_i`$ for the genus of $`N_i`$. We have $`\sum_i q_i=h`$. The intersection pairing on the direct sum of their first homology groups has rank $`2\sum_i q_i`$. It is the pullback of the intersection form of $`Y`$ under a surjection, so has rank $`2h`$. Cutting each $`N_i`$ along a cut system therefore gives altogether a cut system in $`T`$. In detail, the curves have independent homology in $`Y`$ since each has a dual closed curve in its neighborhood crossing just that one cut once, obtained by joining its two copies in the connected cut neighborhood. A disconnected complement in $`Y`$ would give a nonempty relation by taking the boundary of a complementary component incident to another. Removing the cap interiors leaves the cut complement connected, and its genus is zero. For $`h=0`$ no neighborhoods or additional cuts are needed.

## 3. The estimates

Apply the [cellular graph estimate in §2](https://github.com/1337isnot1337/solved-conjectures/blob/9518a7d53b46aff7955cd9ed58be7101f5fdfd42/research/guth-level-components/CUT.md#2-surfaces-carrying-a-short-cellular-graph) to each $`N_i`$. Including the first short cuts, the cost is at most

```math
gr+C\sum_i M_i\sqrt{q_i}\le C' g\sqrt E.
```

On the connected planar complement with $`b=2g+s`$ holes, color all cut copies red and the original boundaries blue. By [the graph-free planar estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/guth-level-components/FREE.md), the full pants cost, including the cuts, is at most

```math
C\big(\sqrt{2g+s}+g\log(2+2g+s)\big)\sqrt E.
```

For $`s\le g^2`$ the logarithm is $`O(\log(2+g))`$. For larger $`s`$ use $`g\log(s/g^2)\le C\sqrt{s}`$ in addition. This proves the first pants estimate.

For the other estimate put $`L=\log(2+g)`$. Instead use the choice of interval count in [§5 of the two-color argument](https://github.com/1337isnot1337/solved-conjectures/blob/ed34e2389e1365835ebc3553631a2d32e2e305c7/research/guth-level-components/PANTS.md#5-hyperbolic-surfaces) on each neighborhood of positive genus. The calculation there is purely in terms of $`M_i,q_i,L`$, valid also for $`q_i=1`$. The copies of the alternating cuts have square sum at most $`C M_i^2 L`$ and are colored blue. The other copies have length sum at most $`C M_i\sqrt{q_i/L}`$ and are colored red. Make the first short cuts and the original boundaries blue as well. Thus the area plus blue square sum and the red length sum are respectively at most

```math
C\left(E+L\sum_i M_i^2\right)\le C' g L E,\qquad
C\sum_i M_i\sqrt{q_i/L}\le C' g\sqrt{E/L}.
```

The planar theorem and Cauchy–Schwarz for the total blue length give the second bound, since

```math
\frac{g}{\sqrt L}\log(2+2g+s)
\le C\sqrt{(g+s)g L}.
```

For this inequality use $`\log(2+2g+s)\le C L+\log(1+s/g)`$ and $`\log(1+x)\le C\sqrt{x}`$. No boundary of a graph neighborhood is required as a pants curve. Only the chosen cuts pass to the planar stage.
