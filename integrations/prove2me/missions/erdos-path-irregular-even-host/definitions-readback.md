# Path irregularity

Let $`m`$ and $`k`$ be nonnegative integers. Let $`H`$ be a simple undirected graph on
```math
V_m=\{i\in\mathbb Z:0\le i\lt m\}.
```
There are no loops or multiple edges. The degree $`\deg_H(u)`$ counts all vertices adjacent to $`u`$ in $`H`$.

A path of length $`k`$ in $`H`$ is a sequence $`v_0,\ldots,v_k`$ of pairwise distinct vertices in which $`v_{i-1}`$ and $`v_i`$ are adjacent for every $`1\le i\le k`$. Length counts edges. Edges between nonconsecutive vertices are allowed. A path of length zero consists of a single vertex.

The graph $`H`$ is **path-irregular at length $`k`$** if all three conditions hold.

**1.** $`k\ge 1`$.

**2.** $`H`$ is connected, meaning that $`V_m`$ is nonempty and every pair of vertices is joined by a path.

**3.** For every path $`v_0,\ldots,v_k`$ of length $`k`$ in $`H`$,
```math
\deg_H(v_0)\ne\deg_H(v_k).
```

If there is no path of length $`k`$, as always happens when $`k\ge m`$, the third condition holds vacuously. The first two conditions still apply. Thus no graph qualifies at length zero, the empty graph never qualifies, and the one-vertex graph qualifies at every positive length.
