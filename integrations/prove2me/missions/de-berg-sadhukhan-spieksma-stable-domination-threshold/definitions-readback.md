A strategy assigns to every natural number n and every simple graph on the natural numbers less than n a finite subset of that graph’s vertices. At n = 0 the only possible output is the empty set.

For every natural number n, simple graph G on the natural numbers less than n, and finite subset D of its vertices, D dominates G exactly when each vertex of G either belongs to D or has a neighbor in D. An isolated vertex must belong to D. In the empty graph the empty set dominates vacuously.

For every natural number n and simple graph G on the natural numbers less than n, the optimum is the infimum in the natural numbers of the cardinalities of finite subsets D such that every vertex of G belongs to D or has a neighbor in D. The full vertex set always qualifies, so this is the least such cardinality. At n = 0 the value is zero.

For every natural number n, simple graph G on the natural numbers less than n, and vertex v, the earlier-neighbor count is the number of neighbors u of v whose index satisfies u < v. The count for vertex 0 is zero whenever that vertex exists.

For every natural number n and simple graph G on the natural numbers less than n, the arrival degree is the maximum over vertices v of the number of neighbors u of v with u < v. The empty maximum in the natural numbers is zero, so the value at n = 0 is zero.

For every natural number n and simple graph G on the natural numbers less than n + 1, the previous graph has vertex indices less than n, and two such vertices are adjacent in it exactly when the same indices are adjacent in G. At n = 0 the previous graph is empty.

For every natural number n and finite subset D of the natural numbers less than n, its lift is the subset of the natural numbers less than n + 1 consisting of the same numerical indices as D. The new index n is outside the lift, and at n = 0 the lift is empty.

For any strategy assigning a finite vertex subset to every simple graph on the natural numbers less than each natural number, any natural number n, and any simple graph G on the natural numbers less than n + 1, the recourse is computed by comparing two subsets of G. Let O be the strategy’s set on the induced graph on the indices less than n, keeping those same indices in G, and let P be its set on G. The recourse is |O ∖ P| + |P ∖ O|, counting both removals and additions. At n = 0 the old set is empty, so the recourse is |P|.

For every natural number n, simple graph G on the natural numbers less than n, and natural number d, the bounded-degree condition holds exactly when every vertex has at most d neighbors. It is vacuous for the empty graph, and at d = 0 it requires the graph to have no edges.

For any strategy S assigning a finite vertex subset to every simple graph on the natural numbers less than each natural number, natural number d, and real number ε, the approximation condition requires that for every natural number n and every such graph G with at most d neighbors at each vertex, the set S chooses on G dominates G and its cardinality is at most the minimum dominating size multiplied by 1 + ε, in the reals. A set dominates when every vertex is in the set or has a neighbor in it, and the minimum is over all such subsets. The bound is automatic at n = 0. For ε < 0 the condition fails on a one-vertex graph, whose only dominating set has size one.
