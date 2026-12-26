# Edge bound for graphs with a restriction on all proper subgraphs

Let n be an integer with n ≥ 10. Call a simple undirected graph G on the vertex set {0, …, n − 1} admissible if it satisfies both of the following conditions.

* G has girth at least six. Every cycle has length at least six, and acyclic graphs are allowed.
* Every proper subgraph H of G with at least one vertex has a vertex with at most two neighbors in H. This includes subgraphs that retain every vertex of G but omit at least one edge.

Every admissible graph has at most 2n − 7 edges.

For any simple undirected graph G on this vertex set, G is admissible and has exactly 2n − 7 edges if and only if G is isomorphic to the Heawood graph. This means that its vertices can be labeled bijectively by seven points Pᵢ and seven lines Lⱼ, with each index ranging over the residues modulo seven. No two points are adjacent and no two lines are adjacent. A point Pᵢ is adjacent to a line Lⱼ if and only if i − j is congruent to 0, 1 or 3 modulo seven.

For every integer n ≥ 15, there exists an admissible graph on this vertex set with exactly 2n − 8 edges.
