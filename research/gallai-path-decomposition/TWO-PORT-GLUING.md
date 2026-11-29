# Exact gluing across two shared vertices

For [Gallai’s path decomposition conjecture](README.md), the [cut-vertex formula](README.md#exact-composition-across-the-block-cut-tree) counts endpoints only. With two shared vertices that is insufficient: concatenating two paths can repeat the other shared vertex. Moreover, two paths in the same side can intersect away from the boundary. There is nevertheless a finite profile giving exact composition through two shared vertices, with a polynomial splice optimization for supplied local decompositions.

## Interface data

Let $`G=H_1\cup H_2`$ be simple, with edge-disjoint sides intersecting in exactly the two vertices $`u,v`$. If the graph has an edge $`uv`$, assign it to one side only. Fix decompositions $`\mathcal P_1,\mathcal P_2`$ into nonempty simple paths. A path that has a boundary endpoint is one of these types:

- $`U_0,V_0`$: it ends at just one port and avoids the other.
- $`U_1,V_1`$: it ends at the named port and uses the other internally.
- $`T`$: its two endpoints are $`u,v`$.

All other paths are inert for splicing at endpoints. Let $`t_i`$ count the $`T`$ paths on side $`i`$. For side $`i`$ form a bipartite graph between its $`U_0`$ and $`V_0`$ paths, with an edge when the two paths are vertex-disjoint in that side. Let $`b_i`$ be its maximum matching size. The profile consists of the path count, the five type counts, and $`b_i`$.

## Exact maximum savings for a fixed pair of decompositions

Every simple merged path has at most two side changes, because each change uses one of the two ports and a simple path visits each port at most once. A two-change path is a triple: one central path of type $`T`$ on one side and two exterior paths on the other. The latter must be of types $`U_0,V_0`$ and vertex-disjoint. These conditions also suffice, since the two sides intersect only in the specified ports.

Choose integers $`x_1,x_2`$ with
```math
0\le x_1\le \min(t_1,b_2),\qquad
0\le x_2\le \min(t_2,b_1).
```
Use $`x_i`$ triples centered on side $`i`$. The two directions can be realized simultaneously: centers use $`T`$ paths while exterior pairs use only $`U_0,V_0`$. Select any required number of pairs from a maximum matching for the opposite side. Vertex-disjointness is required **within** each triple, not between distinct output paths. Subtract the used paths from each type inventory.

Now a one-change path uses one remaining path from each side. Join at a common endpoint port precisely when at least one of the paths avoids the other port. This condition is necessary and sufficient for simplicity, since all possible shared vertices belong to $`\{u,v\}`$. In particular a remaining $`T`$ path may join a clean single-port path at either of its ports, but cannot be used twice in a one-change join. Make the bipartite compatibility graph on the remaining paths and let $`M(x_1,x_2)`$ be its maximum matching size.

The exact maximum saving from $`|\mathcal P_1|+|\mathcal P_2|`$ is
```math
\max_{x_1,x_2}\big(2x_1+2x_2+M(x_1,x_2)\big).
```
For the upper bound, classify the final paths according to whether they make zero, one, or two side changes. The triples consume the stated resources and the one-change paths form a compatibility matching on what remains. For the lower bound realize the triples and extend by a maximum matching of remaining paths. The value of $`M(x_1,x_2)`$ depends only on the type counts, not on which feasible triples were chosen, because its compatibility test is exactly the same for all paths of a given type. There are only quadratically many choices of $`x_1,x_2`$ in the input path count; each evaluation is a bipartite matching (or a constant-size capacitated flow on the types). The maximizing splices can be reconstructed from the two initial disjoint-pair matchings and the final compatibility matching.

To obtain the exact unrestricted path number $`p(G)`$, minimize the two local counts minus this saving over all attainable local profiles. For necessity, cut an optimal global decomposition at each side change: the resulting contiguous fragments are simple local paths that partition the appropriate edges. The optimal global decomposition is among the valid mergers of those fragments. Sufficiency is the direct construction. This does not claim that local profiles of arbitrary sides can themselves be computed in polynomial time.

## Why the disjoint-pair statistic matters

Take $`H_1`$ with its one path $`u-e-v`$. In the first version of $`H_2`$ choose the three paths $`u-a-c`$, $`v-b-d`$ and $`c-d`$. In the second choose $`u-a-c`$, $`v-b-c-d`$ and $`a-b`$. Here a dash means a consecutive edge and all seven vertex names are distinct. Both sides are connected and the two versions have identical type counts and path counts. But only in the first version do the clean $`u,v`$ paths on side two avoid each other. The first admits a triple saving two paths; the second has no triple and saves only one. This is a separation for supplied decompositions, not a claim about the optimally redrawn local decompositions in these two small graphs.

Previous separator methods in [Botler et al.](https://doi.org/10.1016/j.disc.2019.01.020) and [Zhang–Liu–Hong](https://arxiv.org/html/2611.21673v1) use local path modifications in restricted classes. The formula here keeps the local path pieces fixed and separates all legal concatenations from the harder problem of obtaining suitable local profiles. It does not show that every two-separator supplies enough saving for the Gallai bound; the conjecture remains open.
