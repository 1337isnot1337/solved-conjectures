A strategy assigns to every natural number n and every simple graph on the natural numbers less than n a finite subset of that graph’s vertices. At n = 0 the only possible output is the empty set.

For every natural number n, simple graph G on the natural numbers less than n, and finite subset D of its vertices, D dominates G exactly when each vertex of G either belongs to D or has a neighbor in D. An isolated vertex must belong to D. In the empty graph the empty set dominates vacuously.

For every natural number n and simple graph G on the natural numbers less than n, the optimum is the infimum in the natural numbers of the cardinalities of finite subsets D such that every vertex of G belongs to D or has a neighbor in D. The full vertex set always qualifies, so this is the least such cardinality. At n = 0 the value is zero.

For every natural number n, simple graph G on the natural numbers less than n, and vertex v, the earlier-neighbor count is the number of neighbors u of v whose index satisfies u < v. The count for vertex 0 is zero whenever that vertex exists.

For every natural number n and simple graph G on the natural numbers less than n, the arrival degree is the maximum over vertices v of the number of neighbors u of v with u < v. The empty maximum in the natural numbers is zero, so the value at n = 0 is zero.

For every natural number n and simple graph G on the natural numbers less than n + 1, the previous graph has vertex indices less than n, and two such vertices are adjacent in it exactly when the same indices are adjacent in G. At n = 0 the previous graph is empty.

For every natural number n and finite subset D of the natural numbers less than n, its lift is the subset of the natural numbers less than n + 1 consisting of the same numerical indices as D. The new index n is outside the lift, and at n = 0 the lift is empty.

For any strategy assigning a finite vertex subset to every simple graph on the natural numbers less than each natural number, any natural number n, and any simple graph G on the natural numbers less than n + 1, the recourse is computed by comparing two subsets of G. Let O be the strategy’s set on the induced graph on the indices less than n, keeping those same indices in G, and let P be its set on G. The recourse is |O ∖ P| + |P ∖ O|, counting both removals and additions. At n = 0 the old set is empty, so the recourse is |P|.

For every natural number d, the ratio is the real number 2d + 1/2 + √(3d² + 3d + 1/4), with the square root taken in the reals. The value is one at d = 0.
