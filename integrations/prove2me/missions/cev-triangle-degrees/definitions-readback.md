# Degrees of the vertices of one triangle

Let n be any nonnegative integer. Let G be a simple undirected graph on the n vertices labelled 0 through n − 1, with no vertices when n = 0. The degree of a vertex is the number of distinct vertices adjacent to it in G.

For any nonnegative integers d₁, d₂ and d₃, the statement `HasTriangleDegrees G d₁ d₂ d₃` holds exactly when both of the following conditions hold.

1. The entries are in nonincreasing order, so d₁ ≥ d₂ ≥ d₃.
2. There are vertices x, y and z in G for which xy, yz and zx are all edges, and the degrees of x, y and z in G are exactly d₁, d₂ and d₃, respectively.

Since G has no loops, the three vertices must be distinct. Each has two neighbours in the triangle, and every neighbour outside it also counts. One such triangle suffices, regardless of what other triangles occur in G.

Equal degrees are allowed. A triple supplied out of order fails the first condition even if its entries could be rearranged to match a triangle. No triple qualifies when n < 3. For n ≥ 3, every qualifying entry lies between 2 and n − 1 inclusive.
