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

## Simple cycles for many choices of the two pins

A fixed global deficit forces simple cycles of length at least four for a positive fraction of pin pairs. More precisely, for every fixed $0\lt\varepsilon\lt1/2$ and sufficiently large $n$ with $D\le(1/2-\varepsilon)n$, there are $\Omega_\varepsilon(n^2)$ ordered pairs of distinct pins for which one can delete $O_\varepsilon(n^{5/6})$ target edges to make the two-label graph simple. The resulting graph still has at least $\lfloor\varepsilon n/2\rfloor$ linearly independent cycles of length at most $O_\varepsilon(\log n)$.

For an affine plane $H$ that is the perpendicular bisector of at least one pair of vertices, let $h(H)=|P\cap H|$ and let $b(H)$ count the unordered pairs of distinct vertices whose bisector is $H$. For distinct pins $p,q$, the number of unordered pairs of parallel graph edges is the sum of $b(H)$ over these planes containing both $p$ and $q$. Indeed, the targets of two parallel edges are equidistant at both pins precisely when their bisector contains both pins.

We first bound the total number of incidences of one pin with a target-pair bisector, with multiplicity $b(H)$:
```math
\sum_H h(H)b(H)
=\sum_{p,d}\binom{m_{p,d}}2
=O(n^{7/3}).
```
At occupancies at most $n^{1/3}$, this follows from $\sum_{p,d}m_{p,d}=n(n-1)$. For the remaining shells, use the [rich-shell mass bound](#excess-from-small-and-medium-spheres) on dyadic intervals $[k,2k)$ starting at $k\asymp n^{1/3}$. Their contributions are $O(nk+n^3/k^2)$ per interval. Summing the geometric series up to $k\le n$ gives the asserted bound.

Set $K=\lceil 2\sqrt{n/\varepsilon}\rceil$. Call a bisector plane rich for this count when $h(H)\ge K$. Let $`I=\sum_{H\,\mathrm{rich}}h(H)`$ and let $L$ be the number of rich planes. Two distinct planes have at most two vertices in common by convex position. Writing $d_x$ for the number of rich planes through $x\in P$ gives
```math
\frac{I^2}{n}\le\sum_{x\in P}d_x^2\le I+2L(L-1)
\le I+\frac{2I^2}{K^2}.
```
This yields $I\le n/(1-\varepsilon/2)$. Every plane meets $P$ in a planar convex-position set, so Altman's theorem gives $h(H)\le2D+1\le(1-2\varepsilon)n+1$. The total number of ordered pin pairs lying together on any rich bisector plane is at most $`\sum_{H\,\mathrm{rich}}h(H)(h(H)-1)`$, which is at most $(1-\varepsilon)n^2$ for sufficiently large $n$. [Altman, *Some Theorems on Convex Polygons*, Theorem 3](https://doi.org/10.4153/CMB-1972-060-0).

Among the remaining ordered pin pairs, sum their parallel edge pairs. Each plane with $h(H)\lt K$ contributes at most $K h(H)b(H)$, so the sum is $O_\varepsilon(n^{17/6})$. Thus for $\Omega_\varepsilon(n^2)$ ordered pairs the number of parallel edge pairs is $O_\varepsilon(n^{5/6})$. Keeping one edge in each parallel class costs at most that many target edges. In each remaining simple graph, repeat the short-cycle deletion argument above. Even after deleting $\lfloor\varepsilon n/2\rfloor$ cycle edges, at least $(1-\varepsilon)n$ edges remain and the average degree stays above $2+\varepsilon$. The deleted edges again witness independence. Each cycle uses at least two different distance labels on both sides.

For cospherical $P$ this elimination of parallel edges applies to all but $o(n^2)$ pin pairs. Normalize the sphere to be centered at the origin and write $M$ for the maximum number of vertices on a great circle. All the bisector planes pass through the origin. Pairs of antipodal pins number at most $n$ and can be discarded. Project the directions of $P$ to the real projective plane, so each point has weight at most two and planes through the origin correspond to projective lines. Choose an affine chart containing all the projected points. Szemerédi–Trotter bounds the number of planes with at least $k$ vertices by $O(n^2/k^3+n/k)$ for $k\ge4$. Also $b(H)\le n/2$, since reflection across $H$ pairs the targets with bisector $H$. For planes with $h(H)\le n^{1/3}$ use $\sum_H b(H)=\binom n2$ to bound their total parallel-pair contribution by $O(n^{8/3})$. For the other planes sum the bound on the number at each dyadic occupancy, weighted by $n h(H)^2$. This contributes $O(n^{8/3}+n^2M)$. The [large-circle result](large-circle.md#apply-the-rank-bound-to-a-circle-with-arbitrary-angles) gives $M=O(n/\log n)$ under the fixed deficit. Markov's inequality therefore permits deleting $o(n)$ edges to get a simple graph for all but $o(n^2)$ pin pairs. [Szemerédi and Trotter, *Extremal problems in discrete geometry*](https://doi.org/10.1007/BF02579194).

The remaining cycles give the lifted relations just as before. The count excludes reflections producing the same two labels as the sole explanation for the short relations. The argument leaves open whether the abundance of longer simple cycles is itself impossible.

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
