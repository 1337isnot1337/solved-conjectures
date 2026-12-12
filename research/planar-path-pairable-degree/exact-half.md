# Routing every pairing with two half-units per demand

A fractional routing sends a unit of flow along paths for each pair, with total load at most one on each edge. In a half-integral routing each pair gets two paths of weight one half each. Paths may repeat. Equivalently, double every edge and route two copies of each demand by edge-disjoint paths.

**Theorem.** For every even $n\ge400$, there is a simple planar graph on $n$ vertices with maximum degree $\lceil 2n/5\rceil-1$ supporting half-integral routing of every pairing of its vertices. Conversely every simple planar graph admitting even fractional routing of all pairings has maximum degree at least $2n/5-O(1)$.

Thus the leading constant is sharp in both relaxations. [Problem 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=13) requires an integral routing in the original graph. In fact, the graphs below have degree two off the five hubs and fail the original requirement for large $n$ by the [obstruction for low degrees](exact-cells.md).

For the lower bound, the [five-hub proof](LOWER.md) applies with path weights. The cut condition still holds, since all terminals of a smaller side can be paired across it. The separator estimates, bipartite incidence count, weighted planar reduction and final five cuts depend only on planarity and that condition. In Section 5 of that proof, discarding all paths touching a set of edges costs at most its size in flow. Each prescribed pair still has total weight one, and hub edges, transfers and terminal segments are counted with their path weights throughout. Thus the same strict shortfall excludes the octahedron. The upper bound, proved below, includes two finite calculations with an [integer arithmetic verifier](exact-half.py).

## 1. Five hubs and nine types

Use the edges of a triangular bipyramid as types. The apices are $0,1$ and the triangle is $2,3,4$. Write $w_e$ for the number of terminal positions of type $e=uv$, each joined to $u$ and $v$. There are no edges between positions. We require $w_{0i}=w_{1i}=x_i$ for each triangle index $i$. Denote the weight on the triangle edge opposite $i$ by $r_i$. We first route pairings of the positions alone. We will use only the bounds, for some positive real $h$,
```math
17h\le x_i/2\le23h,\qquad 17h\le r_i\le23h .
```

In the doubled graph, send the two copies of each terminal to its two different hubs by one copy of each edge. Reserve the other copies as a transfer between these two hubs. Thus we have supply $w_e$ on each type. A paired set of two positions of types $ab,cd$ contributes a choice of two hub demands
```math
(ac,bd)\qquad\text{or}\qquad(ad,bc).
```
Each choice pairs up the copies belonging to those positions. A coincident pair of hubs is a loop and costs nothing. Concatenating the terminal edges and routed demands and erasing cycles gives paths.

## 2. A routing criterion on five vertices

We give the details for the small network used here. For the broader five-terminal metric theory see [Hirai, Section 1 and reference 14, Karzanov's *Half-integral five-terminus flows*](https://www.math.nagoya-u.ac.jp/~hirai.hiroshi/papers/rev_packing.pdf#page=2).

For integral supply and demands on five vertices, omit loops and let $s_{ij}$ be supply minus demand on each unordered pair. Define
```math
l_i=\tfrac12\sum_{j\ne i}s_{ij},\qquad L=\sum_i l_i,\qquad E_{ij}=l_i+l_j-s_{ij}.
```
Assume all $l_i$ are integers. An integral routing exists exactly when
```math
l_i\ge0,\qquad 0\le E_{ij}\le L.
```
The first two lower bounds are the singleton and two-vertex cut conditions, with slacks $2l_i$ and $2E_{ij}$. Give pairs across the latter cut distance one and pairs within either side distance two, with zero on the diagonal. This is the shortest path metric of a complete bipartite graph. Its scalar product with $s$ is $2(L-E_{ij})$, nonnegative by the triangle inequality in any routing.

For sufficiency, regard $E$ as edge multiplicities. The total is $3L$, and vertex $i$ has degree $L+l_i$. We decompose $E$ into $L$ simple three-edge covers of the five vertices. Each is a two-edge path and a separate edge. If $L=0$ we are done. Otherwise it suffices to find one cover using positive entries, including every full edge (multiplicity $L$), with its degree-two vertex $i$ satisfying $l_i>0$. Subtraction preserves the hypotheses with $L$ reduced by one.

* Two incident full edges exhaust the degree of their common vertex and force all the other $l$ values to vanish. The two remaining vertices must be joined by a full edge. For two disjoint full edges, the remaining $L$ copies all meet the uncovered vertex. Use any of these as third edge. Its endpoint on a full edge has positive $l$.
* Suppose just $uv$ is full. Write $W$ for the other three vertices. At least $L$ copies lie within $W$, by the sum of degrees on $W$, so at least two distinct edges occur there. If some edge from $u$ or $v$ to $x$ in $W$ occurs, we can choose one such edge with the opposite edge in $W$ positive. Otherwise that opposite edge is missing, and all the edges from $u,v$ into $W$ must go to the same $x$. The other two vertices would each have degree below $L$. Use the chosen edge, its opposite and $uv$. If no edges go from $u,v$ into $W$, the $2L$ copies in $W$ make all three edges positive and all three degrees greater than $L$. Any two of those edges work with $uv$.
* With no full edges every vertex has at least two neighbours. Pick $i$ with $l_i>0$. With four neighbours, take any positive edge avoiding $i$ and join $i$ to the remaining two vertices. With three neighbours, use an edge from its nonneighbour to one of its neighbours and proceed the same way. With only two neighbours $x,y$, use both edges if the opposite edge exists. Otherwise every edge meets $x$ or $y$. Their degrees sum to at least $3L$, so one has positive $l$. Each has at least three neighbours since both remaining vertices must meet both $x,y$. Use the previous case.

A cover with centre $i$ and separate edge $jk$ corresponds under the formulas above to $s$ with $+1$ on $ij,ik$ and $-1$ on $jk$. It represents using two edges to supply one path. To compose all such operations, match each requested edge copy (a final demand or one of the two inputs of an operation) with an available copy (an original supply edge or the output of an operation) of the same type. The counts agree by the sum formula for $s$. Trace backwards from each final demand. No output is used twice, so a directed dependency cycle cannot feed a final demand. This yields edge-disjoint walks, which suffice.

Two consequences will be useful. For rational data satisfying the inequalities the same decomposition holds with nonnegative rational coefficients, by scaling. And the cone of semimetrics on five vertices is generated by the fifteen cut metrics and ten complete bipartite metrics above. Indeed, the inequalities say precisely that $s$ has nonnegative product with those 25 vectors. Any semimetric has nonnegative product with each elementary operation by its triangle inequality. The rational decomposition thus proves the assertion by cone duality, using density of rational points in a rational polyhedral cone.

## 3. Continuous choices

For types sharing a hub, pair that hub with itself, and for identical types use two loops. By the triangle inequality these choices minimize cost for every semimetric. On the twelve unordered pairs of disjoint types let a variable count the number using the first pairing from Section 1. For now allow real numbers between zero and the respective multiplicities.

The resulting vectors $s$ form a compact convex set. It meets the cone of nonnegative combinations of the elementary operations exactly when for every semimetric $d$,
```math
\sum_e w_e d_e\ge
\sum_{\text{paired positions of types }ab,cd}
\min(d_{ac}+d_{bd},d_{ad}+d_{bc}).
```
Indeed, if disjoint, the two sets can be strictly separated by a functional nonnegative on the cone and strictly negative on the compact set. Being nonnegative on all elementary operations is exactly the triangle inequalities, which also imply nonnegativity on pairs by adding two inequalities. The displayed difference is the maximum product of $s$ with that functional.

Here is the first finite calculation. Subdivide the semimetric cone by the twelve comparison hyperplanes
```math
d_{ac}+d_{bd}=d_{ad}+d_{bc}
```
for the disjoint pairs. Both sides of the desired inequality are linear on each resulting cone, so we check its extreme rays. A certificate for a ray consists of nine prices $p_e$ such that
```math
p_{ab}+p_{cd}\ge\min(d_{ac}+d_{bd},d_{ad}+d_{bc}),\qquad
\sum_e w_e(d_e-p_e)\ge0.
```
The first inequality ranges over all type pairs including repetitions. Summing it counts each terminal price once. The second is checked over the entire box in Section 1 by combining coefficients of equal weights and taking the worse endpoint per coordinate.

The [verifier](exact-half.py) starts with the 25 generating rays. They are extreme. For a cut metric, vanishing distances within the sides force any summand to be constant across them. For a complete bipartite metric, each same-side distance equals every two-step distance across the cut and back. In a summand these equalities persist. The sums of the entries of any two columns in the two-by-three array of cross distances are the same in both rows. Thus the rows agree, and equal sums in each column force all entries equal.

When cutting a cone by a plane, retain its rays in each closed half-space and insert the intersections with the two-dimensional faces straddling the plane. This is exhaustive since a point in the relative interior of a face of dimension at least three cannot become an extreme ray by one cut. Two rays span such a two-dimensional face exactly when no third ray in the cone is on every active constraint common to them. All these tests and the intersection formulas use integers. The calculation gives 426 cones and 100 rays in their union. The code supplies and checks the prices for 18 representatives under permutations preserving the apex pair, and checks that the orbits cover exactly these rays.

## 4. Rounding the twelve variables

At hub $i$ the supply degree equals the number of terminal copies sent there, so $l_i$ counts the loops at $i$. These are fixed nonnegative integers. Changing the choice for one disjoint type pair changes $E$ by a column of the form
```math
\mathbf e_{ac}+\mathbf e_{bd}-\mathbf e_{ad}-\mathbf e_{bc},
```
where $\mathbf e$ denotes a pair coordinate. Take a vertex of the nonempty bounded polytope given by the variable bounds and $0\le E\le L$ coordinatewise. Write $J$ for the set of its nonintegral variables. The columns on $J$ are independent on the tight rows of $E$, or we could perturb in both directions. Every column has zero degree sums, so the rank is at most five since the unsigned incidence matrix of the complete graph on five vertices has rank five.

The second finite calculation uses only the ten-by-twelve matrix just displayed. Its square minors through order five have absolute value at most one except at orders three and four, where two is possible. The verifier expands in the last column, retaining the nonzero minors for the next order. Thus by Cramer's rule if $J$ is nonempty it has size three or four and each of its variables is half-integral. Call a row odd if its sum over $J$ is odd. The corresponding $E$ entries are strictly between zero and $L$. The even rows must have full column rank on $J$. There is at least one odd row, since otherwise one could use an integral right hand side on a nonsingular minor of full column size in an extension to a basis of five columns. The order-five minors have absolute value at most one and rank five is attained.

Round each of the variables in $J$ up or down by one half. The variable bounds stay satisfied. It suffices to change every even row by at most one and every odd row by at most one half, moving inward or staying fixed on tight rows. For each even row affected by these columns we therefore record whether it is at zero, at $L$, or at an interior integer. At most two can be at $L$, since all entries sum to $3L$ and there are positive fractional entries.

The code checks 54 possibilities for $J$ and 5,328 row patterns. It tests all rounding signs. In the twelve patterns with no successful signs, it rules out the pattern as follows. By Section 2, $E/L$ is a convex combination of the 30 three-edge covers. Every participating cover must omit every zero edge and contain every full edge. Each odd row must occur in some participating cover and be absent from another. For each of the twelve patterns these necessary conditions fail. Thus there is always a rounding. We now have integral hub demands, and Section 2 supplies an integral routing in the doubled graph.

## 5. All even orders and the hub terminals

Write $2n=5p+t$ with $0\le t\le4$. Specify five desired incidence counts, $t$ equal to $p+1$ and the rest $p$. Give the apices equal counts $s$, taking the larger value if $t\ge2$. Denote the three remaining counts by $d_i$. Split $s$ as evenly as possible into three nonnegative integers $x_i$. Put
```math
R=n-2s,\qquad r_i=2x_i+R-d_i.
```
Then $\sum_i r_i=R$, so the total number of positions is $n$ and the number incident to triangle vertex $i$ is $2x_i+R-r_i=d_i$. We have
```math
|x_i-2n/15|\le1,\qquad |r_i-n/15|\le 11/3,
```
by substituting $x_i=s/3+\varepsilon_i$ with $|\varepsilon_i|\le2/3$ and using that $s,d_i$ differ from $2n/5$ by at most one. Thus $h=n/300$ works for $n\ge400$.

The positions form a plane graph with the hubs, by subdividing parallel copies of the bipyramid edges. Choose a directed Hamilton cycle in the bipyramid, for instance $0,2,1,3,4,0$. On each cycle edge $uv$ identify one of its positions with the tail $u$, deleting the resulting loop. The graph is simple since the cycle edges are distinct, and planar by contraction. There are now exactly $n$ vertices, each representing a distinct terminal position. Each hub degree has fallen by one, giving the stated maximum degree.

Pull any pairing back to the positions, route as proved, then contract the five edges and erase cycles in the walks. Contraction causes no edge identifications among the remaining edges. Thus these are valid half-integral routings even when hubs are paired to other hubs.

## Scope and checks

Run `python3 exact-half.py` in this directory with assertions enabled. The two finite enumerations use only the Python standard library and exact integer arithmetic. The verifier counts 107,004 nonzero square minors of orders one through five. It is part of the proof. [Source and earlier search](REVIEW.md) · [Issue 1655](https://github.com/1337isnot1337/solved-conjectures/issues/1655) · [Original integral bounds](README.md).

Cinna Davis directed the research. Codex developed and checked this argument on 12 December 2026. No independent review or Lean verification is claimed.
