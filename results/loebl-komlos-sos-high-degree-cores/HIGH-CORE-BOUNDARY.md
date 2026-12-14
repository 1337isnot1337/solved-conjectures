# Loebl–Komlós–Sós conjecture: the exact high-core boundary

**Partial theorem.** Let $`G`$ be a nonempty finite simple graph, let $`k\ge1`$, and suppose at least half its vertices have degree at least $`k`$. Write $`H`$ for those vertices. If $`\overline d(G[H])\ge k-4`$, then $`G`$ contains every $`k`$-edge tree. In particular, it suffices that the number of high-low edges is at most $`4|H|`$. The unrestricted conjecture is not resolved. Direct written audit only; no independent review, formal verification, or claim of priority.

## A per-tree boundary transfer

Let $`T`$ have $`k\ge2`$ edges and $`\lambda`$ leaves. Let $`C`$ be its nonempty core after deleting its leaves, with $`q=k+1-\lambda`$ vertices. Assume $`\overline d(G[H])\ge q-2`$. If $`C`$ is a non-star tree and contains a vertex $`v`$ that is not adjacent in $`T`$ to any leaf, then $`T`$ embeds in $`G`$.

If $`C`$ already embeds in $`G[H]`$, append each original leaf at its parent, which was mapped to a high vertex. Before each append, no more than $`k-1`$ of that parent's neighbors are used, so there is an unused neighbor. If $`C`$ does not embed, strict inequality is impossible by Erdős–Sós. At equality, [Riordan–Scott, Theorem 2](https://arxiv.org/html/2609.15893v3) says $`G[H]`$ is a disjoint union of cliques of order $`q-1`$.

Every high vertex then has at least $`k-(q-2)=\lambda+1`$ low neighbors. Since $`|L|\le |H|`$, some low vertex $`z`$ has at least $`\lambda+1`$ neighbors in $`H`$ (the lower bound on the cut also shows $`L\ne\varnothing`$). Each component of $`T-v`$ contains at least one leaf of $`T`$: follow a path starting at $`v`$ as far as possible in that branch. Thus $`\deg_T(v)\le \lambda`$. By choice of $`v`$, all its neighbors in $`T`$ lie in $`C`$, so $`\deg_C(v)=\deg_T(v)`$.

Map $`v`$ to $`z`$ and the distinct neighbors of $`v`$ to distinct high neighbors of $`z`$. Each component of $`C-v`$ contains exactly one of those neighbors. Map the remainder of that component into the clique containing its prescribed neighbor. Several components may use the same clique: in total all components have just $`q-1`$ vertices, so no clique can require more than its $`q-1`$ slots. Reserve all prescribed anchors before placing any other vertices. The map is injective and preserves every edge of $`C`$, including the edges to $`v`$; extra host edges are harmless. All parents of the $`\lambda`$ unplaced leaves still map to $`H`$, so use their unused neighbors to append the leaves as before.

## Consequences for every host or every leaf count

If $`T`$ is a path, use [Bazgan–Li–Woźniak, Theorem 4](https://www.lamsade.dauphine.fr/~bazgan/Papers/JGT00.pdf). If its diameter is at most five, use [Piguet–Stein](https://arxiv.org/abs/0712.3382). Otherwise $`C`$ is non-star: deleting all leaves shortens a longest path by two and leaves a path of length at least four. If $`C`$ has no vertex untouched by a leaf, then $`q\le\lambda`$, as each leaf has only one parent. For $`\lambda\le4`$ this would imply $`\mathop{\mathrm{diam}}(T)\le(q-1)+2\le5`$, impossible. Thus for every three- or four-leaf target of larger diameter the per-tree boundary transfer applies. For $`\lambda\ge5`$, $`q-2\le k-6`$, so strict Erdős–Sós on the core applies whenever $`\overline d(G[H])\ge k-5`$. It follows that:

- At $`\overline d(G[H])\ge k-4`$, all targets embed. If the cut has at most $`4|H|`$ edges, summing the high degrees gives this average condition.
- At $`\overline d(G[H])\ge k-5`$, all targets **other than possibly three-leaf trees** embed. An unresolved three-leaf target here must have diameter at least six; no claim is made for it at this lower threshold.
- For any leaf count and $`k+1>2\lambda`$, the per-tree condition $`\overline d(G[H])\ge k-\lambda-1`$ suffices: $`q>\lambda`$ gives a core vertex adjacent to no original leaf, and if the core happens to be a star then the diameter is at most four and the cited theorem applies.

For context and current prior art see the [core and multi-round proof](PROOF.md). This uses the sharp rigidity clause of Erdős–Sós as an external input, not a new equality characterization. The prior spot checks found no identical transfer or broader resolution; that is not a priority claim.

**Audit.** The theorem-count in Riordan–Scott is the order $`q`$ of the pruned tree, not $`k`$. All clique anchors are fixed before choosing other images, and the capacity bound holds even if all components enter the same clique. The only low image in the core is $`z`$, and no missing leaf is attached to it. Low-low edges are neither assumed nor used. The median hypothesis enters both the established path/diameter theorems and the existence of a low vertex with many high neighbors.
