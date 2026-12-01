# Consequences and limits of a deficit at the vertices

These are reductions for the full [Erdős #660](README.md), with a control construction for a proof based on fixed pins.

## Excess from small and medium spheres

Let $P$ be a convex polyhedron vertex set, $n=|P|$, and let $m_{p,d}$ be the number of other vertices at distance $d$ from $p$. If the total number of positive distances is at most $(1/2-\varepsilon)n$, then for every vertex $p$,
```math
\sum_d (m_{p,d}-2)_+ \ge 2\varepsilon n-1 .
```
Indeed, keeping at most two vertices per positive label accounts for at most $(1-2\varepsilon)n$ of the $n-1$ other vertices.

The total mass of shells of occupancy at least $k$ is $O(n+n^3/k^3)$ for all sufficiently large $k$. Let $t$ be the number of those spheres and $I$ their total incidence count with $P$. Any three distinct spheres intersect in at most two points. Concentric distinct ones are disjoint. Otherwise their centers are three distinct vertices, which are noncollinear, so subtracting the squared-radius equations confines a common intersection to a line. Zahl's sphere incidence bound with no common circle for three spheres gives $I=O((nt)^{3/4}+n+t)$. As $t\le I/k$, absorb the $t$ term for sufficiently large $k$. Either the $n$ term dominates, or $I^{1/4}=O(n^{3/4}/k^{3/4})$. [Zahl, *An improved bound on the number of point-surface incidences in three dimensions*, Theorem 1.2](https://cdm.ucalgary.ca/article/download/62120/46736/177677).

Hence, for $k/n^{1/3}\to\infty$, the rich shells account for $o(n^2)$ excess memberships. By summing over the pins, all but $o(n)$ pins still have at least $\varepsilon n$ excess memberships in shells of occupancy between $3$ and $k-1$ under a fixed deficit. This forces the excess to be spread across many vertices, even after excluding very rich spheres.

For a cospherical set the cutoff improves. Normalize the containing sphere to the unit sphere. A shell centered at a vertex meets it in either a circle or a singleton. A circle can arise from at most two vertex centers because its plane determines the direction of the center up to sign. Stereographically project from a point outside the finitely many circles to use the planar circle incidence bound of Janzer–Janzer–Methuku–Tardos. It gives
```math
I=O(n^{2/3}t^{2/3}+n^{6/11}t^{9/11}+n+t).
```
As above use $t\le I/k$ and separate the dominating term. This yields
```math
I=O(n+n^2/k^2+n^3/k^{9/2}),
```
so $k/n^{2/9}\to\infty$ suffices for that model. [Janzer–Janzer–Methuku–Tardos, *Tight bounds for intersection-reverse sequences, edge-ordered graphs, and applications*, Corollary 1.12](https://doi.org/10.1112/jlms.70324).

## Short relations for every pair of pins

For distinct vertices $p,q$, build a bipartite multigraph with the possible squared distances to $p$ on the left and those to $q$ on the right, including zero. Each $x\in P$ contributes an edge joining its labels. The graph has $n$ edges and at most $2(D+1)$ vertices, where $D$ is the total number of positive distances. Under the same fixed deficit, it has $\lfloor\varepsilon n\rfloor$ linearly independent cycle vectors of length $O_\varepsilon(\log n)$, for sufficiently large $n$. Parallel edges count as length-two cycles.

For the proof, while at least $(1-\varepsilon)n$ edges remain, the average degree is at least $2+\varepsilon$ for sufficiently large $n$. If there are parallel edges, take a length-two cycle. Otherwise the irregular Moore bound gives a cycle of length $O_\varepsilon(\log n)$. Delete one edge of the chosen cycle and repeat. The deleted edge in the earliest chosen member of any proposed nontrivial linear dependence does not occur in later cycles, proving independence. [Alon–Hoory–Linial, *The Moore Bound for Irregular Graphs*](https://doi.org/10.1007/S003730200002).

For one such cycle, let $A$ and $B$ be the two alternating sets of vertices of $P$ given by its edge labels. They are disjoint and equally large. Write $u=\sum_{x\in A}x-\sum_{x\in B}x$ and $v=\sum_{x\in A}\lVert x\rVert^2-\sum_{x\in B}\lVert x\rVert^2$. The equal labels cancel at both pins, giving
```math
v=2p\cdot u=2q\cdot u.
```
When $u\ne0$, this places both pins in the affine plane of centers that see equal squared-distance sums on $A,B$. When $u=0$, the lifted sums of $(x,\lVert x\rVert^2)$ agree. The conclusion holds for every pair of vertices. The cycle calculation itself gives no lower bound on the number of pin pairs explained by one particular relation.

## A sparse family of sampled pins can miss the obstruction

Fix any sequence of rational points $p_1,p_2,\ldots$ on the unit sphere, for example a dense sequence. There are full-dimensional convex polyhedron vertex sets $P_j$ on that sphere containing the first $j$ prescribed pins, for which the union of their positive pinned distance labels has size $o(|P_j|)$. Every circle contains only $O(|P_j|^{2/3})$ vertices. The prescribed pins can include four affinely independent vertices.

Write $p_i=a_i/b_i$ with integral $a_i$ and positive denominator $b_i$ in lowest terms. All $b_i$ are odd. Otherwise the sum of the three numerator squares would be zero modulo four, forcing all three numerators even. Let $R$ be an odd common multiple of the first $j$ denominators, and use
```math
P_R=\{x/R:x\in\mathbb Z^3,\ \lVert x\rVert^2=R^2\}.
```
Every point is exposed by its own radial linear functional, and the six signed coordinate-axis points ensure full dimension. For the pin $p_i$, the squared-distance numerator depends on the integer $a_i\cdot x$. It lies between $-R\lVert a_i\rVert_1$ and $R\lVert a_i\rVert_1$, giving at most $2R\lVert a_i\rVert_1+1$ labels.

Hurwitz's three-squares formula for odd $R$ gives
```math
\frac{|P_R|}{R}
 =6\prod_{p^a\,\Vert\,R}
       \frac{\sigma(p^a)-\chi_4(p)\sigma(p^{a-1})}{p^a},
```
where $\sigma$ sums the divisors and $\chi_4$ is the nonprincipal character modulo four. Each factor is at least 1, and a new prime $p\equiv3\pmod4$ with exponent one contributes $1+2/p$. The reciprocal-prime sum in that progression diverges. For each $j$ we can therefore enlarge the common multiple so that $|P_R|/R\ge j^2(1+\sum_{i\le j}\lVert a_i\rVert_1)$. The union of the labels at the prescribed pins is then $o(|P_R|)$. [Hurwitz's formula, as proved in Lagrange, §5](https://www.numdam.org/article/SDPP_1972-1973__14_1_A1_0.pdf), [Hürlimann, Theorem 2](https://cs.uwaterloo.ca/journals/JIS/VOL18/Huerlimann/huerli6.pdf).

For the occupancy bound, project the plane of any circle to a coordinate plane on which the projection is injective. After scaling by $R$, the points become integer points on an ellipse in $[-R,R]^2$. The polygon through these points in order has distinct directed integer edge vectors and perimeter at most $8R$ in the sum-of-absolute-coordinates norm. If there are $s$ points, only $O(T^2)$ of its edge vectors can have norm at most $T$. Taking $T$ a sufficiently small constant times $\sqrt{s}$ shows that the perimeter is $\Omega(s^{3/2})$, so $s=O(R^{2/3})$.

This uses prescribed pins even when their locations become dense on the sphere. It does not impose the fixed deficit at all vertices and makes no assertion about the total intervertex count of the example. A proof using the short relations must exploit their simultaneous occurrence for all pin pairs.
