### A. Common definitions

For a finite simple graph $`H`$ on $`n`$ vertices with vertex lists $`L(x)\subseteq[k]`$, a packing is a partial proper edge coloring using colors in both endpoints’ lists. Each color class is a matching. Maximum means globally maximum cardinality among all such packings.

For a packing $`j`$, write $`M_j(x)`$ for its unused list colors at $`x`$.

- The fan $`F_j(x)`$ is the reflexive transitive closure starting from $`M_j(x)`$, with transitions $`b\to d`$ whenever some vertex $`y`$ misses $`b`$ and $`xy`$ is colored $`d`$. The center $`x`$ remains fixed throughout.
- The shared-missing graph $`S_j`$ consists of adjacent pairs with intersecting missing-color sets. The function $`d_j(x)`$ is its ordinary degree.
- The conflict graph $`C_j`$ consists of adjacent positive-$`d_j`$ vertices with intersecting fans whose edge is colored outside **both** fans.
- Every edge count uses $`x<y`$, counting unordered pairs once. Shared colors and fan intersections contribute no multiplicity.

An important convention is that shared-missing edges need not be uncolored. In a maximum packing they must be colored, since otherwise a common missing color could be inserted. Their existing color belongs to both fans by a single transition, so they cannot simultaneously be conflicts.

**Proof status:** Definitions only. No theorem is proved in this file.
