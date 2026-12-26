# Subgraph conditions and the Heawood graph

Let n be a nonnegative integer and G a simple undirected graph on the integers from 0 through n − 1, with empty vertex set when n = 0. The girth of G is the length of its shortest cycle, or infinity if G has no cycle.

A subgraph H of G is **forbidden** if it differs from G, has at least one vertex and every vertex of H has at least three distinct neighbors in H. A subgraph can differ from G by omitting a vertex or by keeping all vertices and omitting at least one edge.

* **Induced admissibility** means that G has girth at least six and has no forbidden induced subgraph. A subgraph is induced if it contains every edge of G between its vertices.
* **Literal admissibility** means that G has girth at least six and has no forbidden subgraph of any kind, including a proper spanning subgraph.

G is **a Heawood graph** if its vertices can be labeled bijectively by seven points Pᵢ and seven lines Lⱼ, with each index ranging over the residues modulo seven. No two points are adjacent and no two lines are adjacent. A point Pᵢ is adjacent to a line Lⱼ if and only if i − j is congruent to 0, 1 or 3 modulo seven.
