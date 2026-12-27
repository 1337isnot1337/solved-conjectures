# D1 — Definitions

Let $`\omega`$ be the first infinite ordinal and $`\omega_1`$ the first uncountable ordinal. The target ordinal is
```math
\alpha=\omega_1^{\,\omega+1},
```
where the addition and exponentiation are ordinal operations. The vertex set $`V`$ consists of all ordinals strictly below $`\alpha`$, in their usual order. Let $`G`$ be a simple undirected graph on $`V`$.

**Full independent set.** There exists a function $`f\colon V\to V`$ such that $`i<j`$ implies $`f(i)<f(j)`$, and for every $`i,j\in V`$ the vertices $`f(i)`$ and $`f(j)`$ are nonadjacent in $`G`$. Thus the image is an independent set of order type $`\alpha`$ in the inherited order.

**Finitely colorable ball of radius three at a given vertex $`v\in V`$.** Let $`B_v`$ consist of all vertices at graph distance at most three from $`v`$, including $`v`$ itself. Distance is the minimum number of edges in a walk between the vertices, with distance infinity if there is no such walk. There exists a natural number $`n`$ for which the subgraph of $`G`$ induced by $`B_v`$ admits a proper coloring with a palette of $`n`$ colors. Adjacent vertices in the ball must receive distinct colors.

**Cycle of a given length $`m\in\mathbb N`$.** There exist a vertex $`v\in V`$ and a nonempty walk in $`G`$ from $`v`$ back to $`v`$ of exactly $`m`$ edges. The walk must use no edge twice and have no repeated vertex except for the equality of its initial and final vertices. Edges of $`G`$ between nonconsecutive vertices of the walk are allowed.
