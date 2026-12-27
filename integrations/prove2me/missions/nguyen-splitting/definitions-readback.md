# Nguyen splitting — definitions

All four predicates belong to `Prove2MeNguyenSplitting`. Let n be any natural number, possibly zero, and G any simple undirected graph on the vertices 0 through n − 1. All vertex sets below are finite. Cardinalities in inequalities with real parameters are read as real numbers.

## `PureBetween`

For sets A and B, either every u in A is adjacent to every v in B, or every u in A is nonadjacent to every v in B. The choice is made for the entire pair of sets. If either set is empty both alternatives hold vacuously. Disjointness is not required here. If A and B overlap, a shared vertex cannot be adjacent to itself, so only the all-nonadjacent alternative can hold.

## `HasPureBlockade`

For a natural number ℓ and a real number w, there must exist a natural number k ≥ ℓ and a family of vertex sets B(i), one for each 0 ≤ i < k, satisfying the following conditions.

- Every B(i) is nonempty and has size at least w.
- For all distinct indices i and j, the sets B(i) and B(j) are disjoint and satisfy `PureBetween`. Different pairs may choose different alternatives.

No condition is imposed on edges inside a block or on vertices outside the family. The blocks need not exhaust the graph. The integer size of each block is at least the larger of 1 and the ceiling of w, even if w is nonpositive. If ℓ = 0, choosing k = 0 works for every graph and every w. For k = 1 the pair condition is vacuous. Since the blocks are disjoint and nonempty, k cannot exceed n.

## `DirectedFour`

With arguments in the order G, Y, X, there must exist four pairwise distinct vertices a, b, c, d with a in Y and b, c, d in X. Among these four vertices the edges are exactly ab, bc and cd. The pairs ac, ad and bd must be nonedges. Thus the vertices in the specified order form an induced path, with the first endpoint in Y. The graph is undirected. This predicate alone permits overlap of X and Y, but it needs at least one member of Y, three members of X and four distinct vertices in their union.

## `FourSplittable`

For a vertex set S and real x, consider every ordered pair X, Y of vertex sets with disjoint union S, with |X| ≥ x · |S| and Y nonempty. For each such pair there must be a `DirectedFour` witness starting in Y with its remaining three vertices in X. The witness can depend on the partition. The size threshold includes equality.

If no pair qualifies, the predicate is true vacuously. This happens for empty S and, for nonempty S, exactly when x · |S| > |S| − 1, since at least one vertex must be left for Y. In particular x ≥ 1 makes it vacuous. For nonempty S and x ≤ 0, taking X empty and Y = S makes the predicate false. More generally, any qualifying partition with fewer than three vertices in X makes it false, regardless of the edges.
