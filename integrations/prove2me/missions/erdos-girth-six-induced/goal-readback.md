# Edge bound for graphs with a restriction on induced subgraphs

Let n be an integer with n ≥ 10. Consider simple undirected graphs G on the vertex set {0, …, n − 1} satisfying both of the following conditions.

* G has girth at least six. Every cycle has length at least six, and acyclic graphs are allowed.
* For every nonempty proper subset S of the vertex set, some vertex in S has at most two neighbors in S. Equivalently, no nonempty proper induced subgraph has minimum degree at least three. The subgraph induced by S contains all edges of G with both endpoints in S.

Every such graph has at most 2n − 7 edges. For every integer n ≥ 26, there exists such a graph with exactly 2n − 7 edges.
