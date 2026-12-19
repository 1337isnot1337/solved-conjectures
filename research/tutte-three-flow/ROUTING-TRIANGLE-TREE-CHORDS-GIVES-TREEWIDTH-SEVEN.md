# Every induced triangle-tree shore in a minimum obstruction has treewidth at most seven

Let $`G`$ be a globally vertex-minimum simple quintic four-edge-connected graph without a nowhere-zero three-flow. If $`H=G[S]`$ has a spanning triangle-tree $`T`$, then $`H`$ has **treewidth at most seven and carving width at most forty**, independently of the size of the shore and the connectivity of its exterior. The proof routes every extra edge of the induced graph through the faces of $`T`$.

The [exact triangle-tree response](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md#consequences-for-a-minimum-four-edge-connected-obstruction) supplies two facts. Each chord $`xy\in E(H)-E(T)`$ has ends of the same proper color $`i`$. The $`x,y`$ path in $`D_i`$, the incidence tree of color-$`i`$ sites and their opposite edges, uses a set of face labels disjoint from those for all other chords, across all three colors.

Write this path as $`r_0,e_1,r_1,\ldots,e_h,r_h`$, where $`r_0=x`$, $`r_h=y`$, and the $`e_j`$ are edges of $`T`$ joining the other two colors. Choose any endpoint $`w_j`$ of each $`e_j`$. The sequence

```math
r_0,w_1,r_1,w_2,\ldots,r_{h-1},w_h,r_h
```

is a walk in $`T`$. Each step belongs to its own distinct labeled face on the incidence-tree path. For each internal occurrence of a vertex, charge it the two labels of its incident steps. At a fixed site, these charges are disjoint. Within one walk, a step has distinct endpoints and charges its label at most once at either individual site. Distinct walks have disjoint sets of labels. Every charged face contains the site being charged.

A site $`v`$ is on exactly $`\deg_T(v)-1\le4`$ triangular faces, as follows by adding the faces in the construction order. Its total number of internal occurrences across all walks is at most two. For every face $`f`$ at least one of its three vertices receives no charge from $`f`$. Its label occurs either on no walk or on a single step of one walk, with only two endpoints. That vertex of $`f`$ therefore has at most one internal occurrence across the walks, since at most three other labels are available there. Erasing loops within each walk gives a path with at most the same number of occurrences per site.

Replace each site of $`T`$ by the original vertex and one private copy for each internal occurrence on a resulting path. Form a graph $`Q`$ by joining every vertex of a site's group to every vertex of a neighboring site's group along $`T`$. The original vertices carry $`T`$. The chord paths use private copies internally and only original vertices as ends, so their union with this copy of $`T`$ is a subdivision of $`H`$ inside $`Q`$.

A triangle-tree has a tree decomposition by its triangular faces. Starting with the first face, attach each new face as a child of an existing face containing its base edge. In each bag substitute the whole group for each of its three vertices. These bags form a tree decomposition of $`Q`$. Each has at most $`3+2+2+1=8`$ vertices by the preceding charge count. Taking the subdivision subgraph and contracting its paths gives the treewidth bound for $`H`$. The [home-bag construction](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md) converts a width-$`k`$ decomposition of a maximum-degree-$`\Delta`$ graph to a carving decomposition of width at most $`\Delta(k+1)`$. Here $`\Delta\le5`$, giving the bound forty. These two width bounds concern the induced shore; its attachment to the rest of $`G`$ can have arbitrarily many sockets under these estimates.

[Exact checks of anchor traces, affine propagation and routed chord systems](verify_three_cut_triangle_tree_anchors.py).
