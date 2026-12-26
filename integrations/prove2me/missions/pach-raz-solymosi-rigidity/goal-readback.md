# Pach–Raz–Solymosi rigidity theorem

## `Prove2MePachRazSolymosi.dense_flexible_frameworks`

For **each natural number m with m ≥ 2**, there exist a simple graph G on the 4m labels in `Fin (4 * m)` and a placement p of these vertices in the real Euclidean plane satisfying all the following properties together.

1. Distinct vertices have distinct positions under p.
2. G admits a proper vertex coloring using the two available colors. Adjacent vertices must get different colors. No sizes for the two color classes are specified.
3. G has exactly 2m² + 2m unordered edges.
4. For every vertex v, the set of positions of **all its neighbors** is not contained in a line. The set in this condition does not include p(v).
5. For every v, x and y such that x and y are distinct neighbors of v, the three points p(v), p(x) and p(y) are not collinear. This tests each pair of neighbors together with the center.
6. For **every subgraph H of G** with at least three vertices, H is flexible at the restriction of this same p to its own vertex set.

More explicitly, fix any such H. For every neighborhood of the restricted placement there exists a placement q of the vertices of H in that neighborhood preserving the length of each H-edge exactly and changing the distance of at least one pair of distinct H-vertices. Because H is finite, one can say equivalently that for every ε > 0 there exists such a q displacing every vertex by less than ε. The placement and the changed pair may be chosen inside the quantifiers over H and the neighborhood. The changed pair must be a nonedge of H. An edge of G omitted from H carries no length constraint in this condition.

## Scope and boundary cases

- The neighbor set in condition 4 has to contain at least three points, since any set of at most two points is collinear. In particular the minimum degree is at least three. Condition 5 alone would be vacuous at degree zero or one. It also rules out two neighbors on opposite rays from their center. Neither clause universally bans collinearity of arbitrary triples in the whole placement.
- At m = 2 the graph has eight vertices and twelve edges. Its average degree is three, so the minimum degree condition forces degree three at every vertex. There is no claim for m = 0 or 1.
- Subgraphs may omit vertices or edges, retain isolated vertices, be disconnected or even have no edges. The count includes all vertices retained in H. The full graph itself qualifies. Subgraphs on zero, one or two vertices are exempt. Conditions 4 and 5 are imposed on G, with no extra hypotheses on H besides its size and being a subgraph.
- Only p is explicitly required to be injective. No common deformation of all subgraphs, continuous motion or extension of q to a placement preserving every G-edge is required.
