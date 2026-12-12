# A separating square forces a short nonseparating cycle

[Issue #1342](https://github.com/1337isnot1337/solved-conjectures/issues/1342) · Partial result · 12 December 2026

**Theorem.** Let a finite simple triangulation of the double torus have even degree at every vertex. If a four-cycle separates the two handles and every nonseparating cycle has length at least five, the triangulation has a Grünbaum coloring.

We use [the square reduction](README.md). In a counterexample, one punctured torus X has exactly the rim words 1212 and 1111 up to color permutation, the other exactly 1122 and 1221. Call these the first and second sides. The degrees on the two sides at each rim vertex have the same parity, since the two shared edges are counted twice. All interior degrees are even. Throughout the argument we cap the boundary topologically to speak of homology on a torus. A nonseparating cycle on this torus that lies in the patch stays nonseparating in the double torus.

## The possible corner parities

First suppose all four degrees are odd, or the only odd degrees are at two opposite corners. In the first case cap X by a new center joined to the four corners. In the second case cap X by the diagonal joining the odd corners, using a second copy if necessary. The result is an even triangulation of the torus. We show that in some coloring a pair of opposite rim edges have distinct colors, a contradiction.

Propagate three vertex labels on its universal cover as in [the height argument](HEIGHTS.md). The label permutations commute because the torus group is abelian. If they are all even permutations, the dual is cubic bipartite. Give its edges weight one third and perturb alternately by plus and minus one sixth around the dual face corresponding to a chosen corner. This is a simple even cycle, since each triangular face has distinct corners. We have a fractional perfect matching in which one rim edge and its opposite have different weights. A fractional perfect matching in a bipartite graph is a convex combination of perfect matchings. This follows by applying Hall's theorem on its positive edges, subtracting the largest possible multiple of one perfect matching, then rescaling if any weight remains. Some perfect matching separates the two edges. The remaining cycles are even and can be colored alternately.

Otherwise a transposition occurs and every permutation fixes its fixed label. The corresponding vertex set meets each triangle once. Color edges missing that set red. At each vertex of the set, independently alternate blue and green on its incident edges. This gives a coloring.

* For a diagonal cap, if an endpoint of the diagonal belongs to the set then exactly two adjacent rim edges are red. Otherwise the two corners off the diagonal are in the set, and their alternations can distinguish opposite edges.
* For a center cap, if the center is outside the set, opposite corners belong to it and the same choice works. If the center belongs to the set, choose any rim corner v. All edges at v missing the set are red. At each of its neighbors in the set choose the alternation giving blue to the edge to v. These choices are consistent since the center cap is simple. The edges at v are now alternately blue and red by the triangle condition. Interchange red and blue on all edges at v. This changes just the two rim edges at v.

To handle the other patterns, use the dual graph inside a patch, with one dangling edge per rim edge. For any closed walk in its interior part, length modulo two defines a linear functional w on torus homology over the two-element field. Indeed the interior dual graph is a spine of the punctured torus with the interior primal vertices also punctured. Filling in those punctures adds only even facial relations. Capping the last boundary does not change first homology.

For either side choose a coloring using two colors on the rim. In the second side take those two colors, and in the first side we may also take a monochromatic rim with an arbitrary second color. The two-color paths pair **opposite** positions. Switching on a path joining adjacent positions would violate the support. Closing these paths across the cap gives independent homology classes because they intersect once.

In the second side the opposite ends have distinct colors. Each path therefore passes through an odd number of triangles and uses an even number of interior dual edges. To close it one can follow the rim through the two intervening corners. At a corner of degree d that takes $`d-2`$ dual edges. Thus if all corners had even degree, w would vanish on both generators. The dual graph would be bipartite with all four terminal triangles in the same part. Counting edges at the two parts gives a difference of four between two multiples of three, impossible.

By the degree sum, the only remaining pattern has two **adjacent** odd corners. Write the rim of X in cyclic order as a,b,c,d, with a,b odd. Now w on X is nonzero. In the monochromatic coloring the path between bc and da passes through an even number of triangles, hence uses an odd number of interior edges. Closing it through c and d adds an even number.

## A matching with a prescribed pair of terminals

Use a monochromatic rim coloring of X. Each corner has degree at least four. Degree two would give two equal colors on a face. In degree three, interchange the rim color and the color of the sole interior edge at the corner on those three incident edges. This would give a forbidden word.

Delete the triangles at bc and cd. Their third vertices are interior since a triangle with two rim edges is impossible. They are different, since coincidence would give degree three at c. The new patch Y has simple rim of length six. Its odd corners are precisely a and d. The degrees at b,d dropped by one, that at c by two. Let K be the dual graph of the triangles of Y, omitting rim edges. The functional w remains nonzero on K, since deleting the two triangles merely pushes in the boundary.

We claim that **two perfect matchings of K differ in nonzero torus homology**. First see why this suffices. In X use one matching for color 1 and give bc and cd color 1. Every triangle sees color 1 once. The complement consists of dual cycles and a path between ab and ad. Close that path through the cap. The two choices of matching give different total classes of the complement, so choose a nonzero total class.

The value of w on the total class is zero. On each cycle count its vertices. On the path with t triangular vertices count its $`t-1`$ interior edges and the $`\deg_X(a)-2`$ edges in a closure through a. This is congruent to t modulo two. The total number of triangles is even by counting sides. The closed components, including the closed path, are pairwise disjoint. On a torus any two nonzero classes of disjoint curves coincide, since the mod-two intersection form is nondegenerate of rank two. Thus every nonzero component class equals the total class. Every component has w zero. The cycles are even and t is even, so alternation of colors 2 and 3 gives equal colors at ab and ad. This contradicts the first support.

## Existence of a perfect matching

For a set of triangles of Y, its boundary count includes the exposed rim edges. Each nonempty set has boundary count at least three, since the boundary is even at vertices, the graph is simple and the patch has boundary. A count of three gives a separating triangle on the capped torus. The set must be the disk side. Indeed if it were the punctured torus side, replacing it in X by a single triangle would preserve the rim support, as in the [small-cut proof](CLOSURES.md). This would give a planar disk with the first support, impossible by the [opposite-path test](FIVE.md).

By [Tutte's matching theorem](https://doi.org/10.1112/jlms/s1-22.2.107), if K had no perfect matching, deleting some set Z of its vertices would leave at least $`|Z|+2`$ odd components, since K has even order. The total boundary count of the odd components is at most $`3|Z|+6`$. Equality is forced, every component has boundary three, and the three slots of each vertex in Z go to these components. There are no other components, by connectivity. Each disk side has bipartite dual by interior evenness. Its three terminal triangles lie in the same part by counting degrees modulo three. Choose those parts consistently and put Z in the other part. This contradicts nonzero w.

## Finding a component that carries the genus

Choose a largest independent set I of K **subject to** $`|N(I)|=|I|`$, allowing the empty set. Write $`S=N(I)`$ and let U be the graph after deleting I and S. Every perfect matching pairs I bijectively with S. Thus U has a perfect matching, and any nonempty independent set in U has strictly more neighbors in U than its own size. Equality would allow adding the set to I. In particular each component of U is nonbipartite.

Let l count edges within S, let h count exposed rim edges at S, and let m be the total boundary count of U. Counting the three slots at I and at S gives

```math
m=6-2(l+h).
```

Indeed, the number of exposed edges at I equals twice l plus h plus the edges from S to U.

If U is empty, mark in Y the l primal edges between two S triangles and the h rim edges incident with S. These are three edges. Their odd vertices are a,d. To see the parity, read the triangle types around a vertex, appending a fictitious S at both ends at a boundary vertex. Only SS can be an equal pair. The number of changes is even and the number of pairs is the vertex degree. By simplicity, three edges with those odd ends form a simple path from a to d. Adding ad gives a four-cycle. On interior dual loops the parity of crossings with this cycle equals w, by counting equal pairs along the loop. This gives a nonseparating four-cycle, contrary to hypothesis.

Take a component H of U. A regular neighborhood of H in the torus can be made from its triangles by separating sectors at primal vertices and removing a small disk at each vertex fully surrounded by these triangles. Fill just those small disks back in. The remaining boundary circles trace closed walks of total length at most m in primal edges. If this subsurface had genus zero, the nonzero value of w on an odd cycle of H would have to be detected on some boundary circle, since the boundary classes generate. At least two boundary circles would be nonzero in torus homology, since their sum is zero. Each would use at least five edges, contradicting $`m\le6`$. Hence H carries the genus of the torus. Its complementary regions are disks. Equivalently, a regular neighborhood of genus one in a torus has one complementary disk per boundary circle, by Euler characteristic.

## Changing the matching around the torus

Lift the cellularly embedded H to the connected torus double cover defined by w. The lifted graph is bipartite, with sheet exchange interchanging black and white. Indeed the color of a lifted vertex can be defined by path length parity. The cover restricted to H is connected since H has an odd cycle. Its two parts have equal size.

Every nonempty proper subset of either part has strictly more neighbors than its size. Identify each part with the vertices of H. For a subset A consider $`B=A\setminus N_H(A)`$. This is independent with all neighbors in $`N_H(A)\setminus A`$. If B is nonempty, strict expansion in H proves the assertion. Otherwise $`A\subseteq N_H(A)`$, and equality would contradict connectivity for proper nonempty A. Hall's theorem after removing the two ends of any prescribed edge now gives a perfect matching containing that edge. Averaging such matchings over all edges and both sheets gives an invariant fractional perfect matching F strictly between zero and one everywhere. There are no degree-one vertices by strict expansion.

Let M be the lift of a perfect matching of H, using its zero-one edge weights. Orient edges from black to white. The difference $`F-M`$ is a circulation negated by sheet exchange. It has zero real homology since the sheet exchange of a connected torus double cover acts trivially on homology, being a translation in a lattice model. Consequently it is a boundary of a real face chain. By antisymmetrizing, choose opposite coefficients on exchanged faces. Across each edge the two coefficients differ strictly, since $`F-M`$ is nowhere zero.

Replace the coefficients by bits, taking one on positive faces and zero on negative faces. Split zero faces in exchanged pairs, giving opposite bits. No face is fixed since base faces are disks. Take the boundary of this new chain. Its coefficients are zero or have the sign of the old difference, with absolute value one in the latter case. Adding this circulation to M gives another zero-one perfect matching. It descends, since the bits are complemented under sheet exchange and the black-to-white orientation also reverses.

The symmetric difference downstairs has nonzero mod-two class. Take any dual path from a lifted face to its mate. It crosses the changed edges an odd number of times by the opposite bits. Its projection is a closed test curve. Extending both matchings by the same choices off H proves the claim and completes the proof.
