# A four-terminal core of bounded Euler genus has bounded order

Let $`K`$ be either [four-terminal obstruction](TWO-FOUR-TERMINAL-OBSTRUCTIONS-COVER-THE-INTERIOR.md) from any edge of a smallest cubic counterexample $`G`$, and let $`g`$ be its minimum Euler genus. There is an absolute, computable constant $`C`$ such that $`|E(K)|\le C\,10^g`$. Every fixed positive Euler genus therefore admits only finitely many such cores up to isomorphism, including their four marked divergences. Since the two cores together cover all $`(3n-10)/2`$ interior edges, a uniform genus bound for both would give a finite test for the five-flow conjecture. A separate face count excludes all planar cores and gives a linear genus lower bound for any core with at least $`(3n-10)/4`$ edges. [Nonplanarity and the sharper large-core bound](LINEAR-GENUS-BOUND-FOR-A-LARGE-FOUR-TERMINAL-CORE.md).

## Short dual cycles and physical cuts

The core is simple, two-vertex-connected and has girth at least five. Every cyclic cut has size at least four. Only the four charged vertices can have degree two. Suppress the degree-two vertices to give $`K_0`$. The entire core cannot be a cycle, since such a cycle would have at least five degree-two vertices. A suppressed path returning to its own end would make that end a cut vertex of $`K`$. Thus $`K_0`$ is loopless. It is bridgeless and has minimum degree at least three. A two-edge bond in $`K_0`$ would have a cycle on each side, since a connected tree shore of order $`v`$ has boundary at least $`v+2`$. Restoring the paths would give a cyclic cut of width two in $`K`$. Hence $`K_0`$ is three-edge-connected.

Assign each suppressed path's internal vertices to one of its ends. This partitions $`V(K)`$ into connected bags for $`K_0`$ and preserves all cut sizes under lifting. Each vertex of $`K`$ in turn represents a nonempty connected bag in the original interior $`G-\{u,v\}`$. A cut of $`K_0`$ of width $`w`$ therefore lifts to a cut of $`G`$ of width at most $`w+4`$, leaving $`u,v`$ outside. Measure a shore of $`K_0`$ by the number of original vertices in its bags. These vertex weights are positive. At most $`L(w+4)`$ distinct nonempty proper shore sizes have width at most $`w`$, by [the ambient cut profile IP1](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md).

The [bound on bonds through a specified edge](BOUNDED-BONDS-THROUGH-AN-EDGE-AND-SIMULTANEOUS-DELETION-CORES.md#counting-physical-bonds-through-one-edge) applies with these positive weights. Its proof only uses that strict inclusion of shores changes their size. Hence at most
```math
               Z=\sum_{j=0}^3\binom{4(L(8)+2)}{j}
```
bonds of width at most four in $`K_0`$ contain any specified edge.

Choose a cellular embedding of $`K_0`$ on a closed connected surface $`\Sigma`$ of Euler genus at most $`g`$, taking a regular neighborhood of the graph and capping its boundary curves if necessary. In its geometric dual keep a single representative of each bundle joining distinct vertices. Associate to every other edge in such a bundle its two-edge cycle with the representative. Associate to each loop its one-edge cycle. Give each chosen cycle its class in $`H_1(\Sigma;\mathbb F_2)`$. A set of dual edges is a boundary modulo two precisely when its primal edges form a cut: the dual faces in the two-chain correspond to the selected primal vertices. None of the chosen cycles has zero class, by three-edge-connectivity of $`K_0`$.

Two chosen digons in the same bundle cannot have the same class, since their symmetric difference would be a two-edge cut. All chosen cycles of any one class are consequently edge-disjoint. Fix a cycle of that class and one edge on it. Its union with each other chosen cycle of the class is a nonempty cut of size at most four. Both shores are connected, since two components of a shore would contribute at least six boundary edges. These are distinct bonds through the fixed edge, giving at most $`1+Z`$ cycles in the class. Mod-two first homology has size at most $`2^g`$, also for nonorientable surfaces. Restore at most four subdivisions in the primal. Each duplicates a dual adjacency or adds one further loop. In total at most
```math
                  h_g=4+(2^g-1)(1+Z)
```
edges of $`K^*`$ have to be discarded to obtain a simple graph. In genus zero only the subdivisions contribute.

In fact a planar obstruction needs subdivisions on at least two distinct edges of $`K_0`$. Its dual face coefficients can be consistently oriented and give all circulations, since the sphere has zero first homology. With just one subdivided edge, all its parallel dual inequalities constrain the same difference of two face colors. At most four differences are forbidden if that path has at most three internal vertices. If it has four, all charged vertices lie on it. Orient the physical path consistently. Its first and last reference currents then agree since the divergences along the path sum to zero, and their dual inequalities coincide. Again at least one difference is allowed. Precolor the two dual endpoints with an allowed difference. The simple representative edge can be placed on the outer face, and every compatible coloring of that edge extends by the planar five-correspondence extension theorem. With no subdivided edges the same theorem gives a coloring directly. [Postle and Smith-Roberge, Theorem 3.5](https://arxiv.org/abs/2303.16997).

## Critical correspondence constraints with boundedly many marked vertices

Fix any current of the prescribed divergence over $`\mathbb F_5`$, allowing zeros. All others differ from it by a cellular one-cycle in $`K`$. Fix representatives for the classes modulo boundaries of faces. There are at most $`5^g`$ such choices, since $`\dim H_1(\Sigma;\mathbb F_5)\le g`$. In each class we can vary one coefficient in $`\mathbb F_5`$ per face. On an edge with distinct incident faces, nonvanishing forbids one bijection between their two color sets. Indeed the two incident face coefficients occur with signs $`\pm1`$, allowing the equal-sign case on a nonorientable surface. A dual loop imposes a condition only on its single endpoint.

No class has a solution with every edge nonzero. For each class take a minimal set of its edge inequalities that already has no solution. Their union covers all edges of $`K`$: the current vanishing just on $`e`$ has some class, and in that class every unsatisfiable subset must contain $`e`$. Within one minimal set retain one of its actual inequalities at each nonloop adjacency. Discard its other inequalities and mark their endpoints as $`X`$. There are at most $`h_g`$ discarded inequalities and at most $`R_g=2h_g+1`$ marked vertices, allowing one arbitrary extra mark if necessary. The remaining simple embedded graph $`D`$ consists of its edge endpoints and the marks. Its correspondence constraints have five colors at every vertex.

Unless $`D`$ consists only of isolated marks, it is $`X`$-critical: for every proper subgraph containing the marked vertices there is a coloring of $`X`$ extending over that subgraph and failing to extend over $`D`$. Choose a missing edge of the subgraph. Minimality gives a solution of the original class constraints in the chosen set except for that edge. Its colors on $`X`$ satisfy all the discarded constraints, as these depend only on $`X`$. An extension to $`D`$ would thus solve the whole chosen set. A deleted unmarked vertex has an incident edge, so the argument also covers vertex deletions.

## A uniform bound on the lengths of the annular pieces

Turn the marks into single-vertex rings by puncturing the surface in small disks whose closures meet $`D`$ only at their respective marked vertices. The family of simple embedded graphs that are critical relative to their marked vertices for some five-color correspondence assignment is closed under cutting along a disjoint curve and capping the cut. Neither the abstract graph nor the extension test changes. [Postle and Thomas, Definition 6.19 and the single-vertex ring construction](https://arxiv.org/abs/1609.06749).

Here is a disk bound for this family. Suppose a curve bounding an open disk meets the graph in $`q`$ vertex visits, splitting repeated visits into separate boundary copies. The open disk has no ring vertices. For $`q=0,1`$, planar five-correspondence colorability with a prescribed color at one boundary vertex lets every outside coloring extend, so criticality excludes any interior vertex. For $`q\ge2`$, join consecutive visits by new paths of length two along the rim, with empty forbidden matchings. This gives a simple outer cycle of length $`2q`$, including when $`q=2`$. Take a minimal subgraph containing this cycle and preserving exactly the set of its extending colorings. It must retain every old interior vertex and edge. If it omitted one, criticality would provide an exterior-compatible witness extending over the weakened disk. The repeated boundary copies get identical colors from that witness, the rim paths impose no condition, and preservation would extend the witness over the original disk. The planar critical bound gives at most $`51(2q)`$ vertices in the retained graph. Thus the number of interior vertices is at most $`204(q-1)`$ for $`q\ge2`$. This is the disk inequality for a hyperbolic family, with $`c=204`$. [Postle and Smith-Roberge, Theorems 1.14 and 3.5](https://arxiv.org/abs/2303.16997).

Put
```math
 d=\lceil3(2c+1)\log_2(8c+4)\rceil,\qquad k=2d,\qquad
 \ell=4(c+1)(10d+3).
```
By the sleeve decomposition theorem, $`D`$ has a base on at most $`702d(c+1)(g+R_g)`$ vertices, with at most $`3(2g+R_g)`$ cylinders attached. Each cylinder has disjoint successive cycles $`C_0,\ldots,C_m`$ of lengths at most $`k`$. The closed annulus between consecutive cycles contains at most $`\ell`$ vertices. [Postle and Thomas, Definitions 6.26–6.27 and Theorem 6.30](https://arxiv.org/abs/1609.06749).

In the original closed surface, the annulus bounded by $`C_0,C_i`$ for $`1\le i\le m`$ gives a shore of the full primal $`K`$: take the primal vertices in its open annulus. Every crossing primal edge is dual to a boundary edge, so the cut size is at most $`2k`$. Between any two consecutive cycles there is a face of the **full** cellular dual $`K^*`$. Indeed the open annulus contains a point outside its drawing, and the connected open face containing that point cannot cross either boundary cycle. Thus every step adds a primal vertex. These shores are nonempty and proper; a face also lies on the other side of the annulus boundary. Lifting through the nonempty bags to the original $`G`$ gives strictly increasing original sizes with cuts of width at most $`2k+4`$. [IP1](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md) therefore gives $`m\le L(2k+4)`$, including when the individual cycles do not separate the closed surface. This use of the original cut profile controls the length of a cylinder in the actual obstruction.

Set
```math
 V_g=702d(c+1)(g+R_g)+3(2g+R_g)\ell\,L(2k+4).
```
The simple graph of each class has at most $`V_g`$ vertices, also in the isolated-mark case. A simple graph on this surface has at most $`3V_g+3g`$ edges by Euler's inequality. Restoring the discarded constraints and summing over the classes gives
```math
                    |E(K)|\le 5^g\big(3V_g+3g+h_g\big).
```
All constants except $`g`$ in the right-hand side are absolute, and $`h_g,R_g,g`$ are each $`O(2^g)`$. This proves the bound. It gives an order bound for either one of the two cores under a genus hypothesis; it leaves the unrestricted genus open.
