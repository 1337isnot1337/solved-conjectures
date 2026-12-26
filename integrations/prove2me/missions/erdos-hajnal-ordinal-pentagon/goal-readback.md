# G1 — Proposition

Let $`\omega`$ be the first infinite ordinal, let $`\omega_1`$ be the first uncountable ordinal, and put $`\alpha=\omega_1^{\,\omega+1}`$ using ordinal arithmetic. Let $`V`$ be the set of ordinals strictly below $`\alpha`$, with its usual order.

For every simple undirected graph $`G`$ on $`V`$, **both** of the following assertions hold. In each assertion, a full independent set means the image of a strictly increasing map $`f\colon V\to V`$ such that $`f(i)`$ and $`f(j)`$ are nonadjacent in $`G`$ for all $`i,j\in V`$.

1. Suppose that for every vertex $`v`$ there exists a natural number $`n_v`$ such that the subgraph induced by all vertices reachable from $`v`$ by a walk of at most three edges, including $`v`$ itself, admits a coloring with $`n_v`$ colors in which adjacent vertices have different colors. The number of colors and the coloring may depend on $`v`$. Then $`G`$ has a full independent set.

2. For every odd natural number $`m\ge 7`$, either $`G`$ has a full independent set or $`G`$ contains a cycle of exactly $`m`$ edges, or both. Such a cycle is a closed walk with no repeated edge and no repeated vertex except for the return to the starting vertex. Chords are allowed.

The second assertion applies to every such graph independently of the coloring hypothesis in the first assertion.
