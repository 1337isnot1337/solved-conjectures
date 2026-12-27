# Nguyen splitting — theorem statement

## `Prove2MeNguyenSplitting.four_vertex_counterexamples`

For every pair of real numbers x and y satisfying **0 < x ≤ y ≤ 1/256**, and every natural number N, there exist a natural number n and a simple undirected graph G on the vertices 0 through n − 1 such that **n ≥ N** and **n > 1/x⁴**. The same graph must satisfy both exclusions below. All comparisons involving real numbers use the real values of the integer sizes.

### No qualifying pure blockade

For every natural number ℓ with **1/√y ≤ ℓ ≤ 1/x**, there is no family of k ≥ ℓ pairwise disjoint nonempty vertex sets, indexed from 0 to k − 1, in which

- each set has size at least n/ℓ⁸, and
- for each pair of distinct sets, all edges between them are present or all are absent, with the choice allowed to vary by pair.

Here k is a natural number. The upper bound 1/x applies to ℓ. A family with k larger than that bound would still be forbidden if it met the conditions for an eligible ℓ. The width uses ℓ in the denominator even when k exceeds ℓ. The sets need not cover all vertices.

### No qualifying splittable set

For **every** vertex subset S with **|S| ≥ y²n**, there must be **some** ordered partition of S into disjoint sets X and Y with |X| ≥ x · |S| and Y nonempty for which the required induced path is absent. More explicitly, there are no pairwise distinct a in Y and b, c, d in X for which ab, bc and cd are edges and ac, ad and bd are nonedges. The partition can depend on S. Other partitions of the same S may contain such a path.

### Boundary cases and status

Equality is allowed at x = y, y = 1/256 and n = N. The bound n > 1/x⁴ is strict even when N = 0. The assertion gives arbitrarily large orders for each fixed admissible pair x, y. It does not require a graph at every sufficiently large order.

Neither exclusion has an empty range here. Since 1/√y ≥ 16 and 1/x ≥ (1/√y)², the interval for ℓ contains a positive integer. Since 0 < y² < 1 and n > 0, the whole vertex set qualifies and the empty set does not. If a qualifying S had no admissible partition, it would be splittable vacuously, so the second exclusion really requires a partition witnessing failure for each such S.

The supplied declaration ends in `by sorry`. This is a readback of the assertion only.
