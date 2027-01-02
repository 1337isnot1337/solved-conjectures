# A large matching can be removed while keeping a bridgeless spanning graph

Let $`G`$ be a connected cubic graph of cyclic edge connectivity $`p\ge6`$. Every matching $`M`$ contains a subset $`R`$ such that $`G-R`$ is connected and bridgeless and

```math
 |R|\ \ge\ \frac{(p-2)(p-3)}{p(p-1)}|M|\ \ge\ \frac25|M|.
```

If $`G-M`$ is connected, the first fraction improves to $`(p-3)/(p-1)`$. In an order-minimum five-flow counterexample, **every proper partial matching of the exposed ends** admits a five-flow, assigning zero to all unused ends. When $`M`$ crosses a prefix in the [extremal vertex layout](EDGE-EXCHANGES-THROUGHOUT-A-VERTEX-LAYOUT.md), every full pairing with even one same-side pair also admits a five-flow, regardless of how the other ends are paired.

## Retaining enough matching edges

Put $`m=|M|`$ and $`H=G-M`$. Every vertex of $`H`$ has degree at least two, so every component contains a cycle. If there are $`q\ge2`$ components, each has at least $`p`$ matching edges leaving it, giving $`pq\le2m`$. Join the components using a set $`A\subseteq M`$ of $`q-1`$ edges. For $`q=1`$ take $`A=\varnothing`$. In both cases $`a=|A|\le2m/p`$.

In the connected graph $`H'=H+A`$, both sides of any bridge contain a cycle. The component on either side has at most one vertex of degree below two and cannot be a tree. The corresponding cut therefore contains at least $`p-1`$ edges of $`M\setminus A`$. Contract the components of $`H'`$ after removing all its bridges to obtain a tree $`T`$. Each unused matching edge determines a path in $`T`$. Covering all tree edges by paths of restored matching edges suffices: each old bridge then lies on a cycle, all other old edges retain their cycles, and each restored edge closes a cycle.

Root $`T`$ and split each path at the least common ancestor of its ends into at most two nonempty paths directed toward the root. Weight each directed path $`1/(p-1)`$. Every tree edge receives total weight at least one. The edge-by-path incidence matrix is totally unimodular. Indeed, orient tree edges toward the root, let $`D`$ be the reduced incidence matrix of the tree, and form $`L`$ from the incidence columns of the directed links between path ends. The path matrix is $`D^{-1}L`$. Each square minor equals, up to sign, the determinant of $`D`$ with the corresponding columns replaced by columns of $`L`$, divided by $`\det D=\pm1`$. Such incidence determinants are zero or $`\pm1`$. The linear program covering every row to level one with nonnegative path weights thus has an integral minimum for the sum of weights. Restore the original matching edge for each selected path, counting repeated choices once. This takes at most $`2(m-a)/(p-1)`$ additional edges. [Rooted path splitting in tree augmentation](https://arxiv.org/abs/2104.07114).

The unused edges form $`R`$. Its complement is connected and bridgeless and

```math
 |R|\ge(m-a)\left(1-\frac{2}{p-1}\right).
```

The bounds for $`a`$ give the assertions. If $`T`$ has no edges, no additional matching edge is needed.

## Full and partial physical reconnections

Take a cubic five-flow counterexample of least order $`n`$. It has cyclic edge connectivity at least six. The ends of $`R`$ are $`2r`$ distinct vertices, $`r=|R|`$, each of degree two in $`G-R`$. Joining any chosen disjoint pairs of them preserves connectedness and bridgelessness since $`G-R`$ is already connected and bridgeless. For a proper partial matching suppress every vertex with an unused end. Suppression preserves bridgelessness and preserves nowhere-zero flows along the resulting paths. The resulting cubic graph has fewer than $`n`$ vertices, or the graph to be suppressed is itself a cycle, which admits a two-flow. Thus every proper partial matching has a five-flow. On lifting, unused ends have current zero and joined pairs have nonzero opposite outward currents. [Minimum-order hypotheses and modular flows](README.md#target-and-sources).

In particular every nonempty $`S\subseteq R`$ is the **exact** zero set of a circulation on $`G`$: omit those edges, use the original wiring on the others and lift. For $`r\ge2`$, choosing $`S=R\setminus\{i\}`$ for each $`i`$ gives $`r`$ linearly independent circulations. Normalize each to one on its unique nonzero coordinate in $`R`$. Their restrictions to $`R`$ form the standard basis, and each is nonzero on every edge outside $`R`$. A further circulation vanishes on all of $`R`$ and nowhere else.

The partial matching conclusion allows trivalent trees as well as wires. Take a forest of connectors whose leaves attach to distinct used ends and whose ordinary vertices all have degree three. Each component must have at least two used ends. If there are $`s`$ unused ends and $`t`$ new ordinary vertices, $`t<s`$ suffices. Every connector edge separates nonempty sets of attachment ends within its tree and therefore lies on a cycle through $`G-R`$. Suppressing the unused ends gives order $`n-s+t<n`$ and the same lifting argument applies.

Finally choose the minimum-order counterexample and prefix layout by minimizing the sum of prefix widths, as in the [layout theorem](EDGE-EXCHANGES-THROUGHOUT-A-VERTEX-LAYOUT.md). Suppose $`M`$ crosses one prefix cut. Under any full pairing of the ends of $`R`$, each prefix width weakly decreases. On a prefix before the selected one, every new crossing uses a distinct selected left end in the earlier prefix, each of which was formerly on a crossing edge. On a later prefix use the selected right ends past that prefix. If a pair lies within one side of the selected cut, its width strictly decreases. Since **every** full pairing gives a bridgeless graph, layout minimality supplies a five-flow for every pairing with a same-side pair. Any remaining nonflowable full wiring pairs the two sides bijectively. The original wiring is still nonflowable by hypothesis; no uniform upper bound on $`r`$ follows here.
