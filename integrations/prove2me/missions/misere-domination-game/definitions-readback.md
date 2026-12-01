For natural n, the path relation on vertices numbered 0 through n − 1 connects u and v exactly when u + 1 = v or v + 1 = u, using natural-number addition. There are no edges for n = 0 or n = 1.

For natural n, the cycle relation on vertices numbered 0 through n − 1 connects two vertices when their numbers differ by 1, or when one is n − 1 and the other is 0. The wrap-around condition uses the equation that the last vertex’s number plus 1 equals n. At n = 1 the wrap-around condition relates the sole vertex to itself. At n = 0 there are no vertices.

For any vertex type V, any binary relation E on V, any subset S of V, and any vertex v, choosing v updates S to S ∪ {u : u = v or E(v,u)}. In particular a chosen vertex is included whether or not it was already in S and whether or not the relation includes a loop there.

For any vertex type V, any binary relation E on V, any subset S of V, and any vertex v, choosing v updates S to S ∪ {u : u = v or E(v,u)}. For any V, E and S as above and any natural step budget, the winning predicate at budget 0 is true. At budget f + 1 it is true exactly when S = V or there exists a vertex v whose updated set properly contains S and for which the winning predicate at budget f on that updated set is false. A vertex already in S is an allowed choice if its update strictly enlarges S. If V is empty, the winning predicate is true at every budget.
