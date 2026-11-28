# Reserving a spanning tree to pair low-degree vertices

This reduction applies to the unrestricted [Gallai conjecture](README.md). Let $`G`$ be a minimum-order, minimum-edge counterexample, let $`q`$ count its vertices of degree one or two, and delete them to obtain $`H`$. A deleted vertex's **support** is its neighbor set. The [disjoint-support reduction](CONNECTOR-RINGS.md#degree-two-neighborhoods-in-a-minimum-counterexample) guarantees that the supports are disjoint, lie in $`H`$, and for a two-vertex support the edge between its vertices remains. Consequently $`H`$ is connected: shortcut a route through a degree-two vertex using that edge, and never enter a leaf.

## A path removal that preserves connectivity

Reserve a spanning tree $`S`$ of $`H`$ and take any spanning forest $`F`$ of $`H-E(S)`$ (not necessarily a maximum one). Choose a representative in each support, and let $`q_i`$ count representatives in component $`i`$ of $`F`$. There are
```math
r=\sum_i\lfloor q_i/2\rfloor
```
edge-disjoint simple paths in $`G`$ whose deletion leaves a connected graph on $`|V(G)|-2r`$ vertices after discarding exactly the $`2r`$ selected low-degree vertices. To construct them, within each component of $`F`$ pair all but at most one representative by edge-disjoint tree paths. This follows by rooting the tree and passing at most one unpaired representative and its route from each processed child. Pair available routes at each node (also including a zero-length route if that node is marked), and send any leftover to the parent. Each edge serves at most one route.

On a resulting route between supports $`A,B`$, start at its last vertex in $`A`$ and stop at the first subsequent vertex in $`B`$. This interval exists because the route ends in $`B`$ and the supports are disjoint. The trimmed connector meets these supports only at its endpoints. Extend it through both low-degree vertices, using the other member of a support as the new endpoint if the corresponding low-degree vertex has degree two. Each extension is simple, uses every incident edge at its two low-degree vertices, and does not overlap the other extensions in edges. Internal intersections with supports not selected for this particular pair do not matter: the new edges of any extension all touch low-degree vertices outside $`H`$. No reserved edge of $`S`$ was used. Removing the paths leaves that tree and all edges incident with unselected low vertices, so all remaining vertices stay connected.

If $`r\ge1`$, induction on the smaller connected graph plus the $`r`$ removed paths gives the Gallai bound. In a smallest counterexample, therefore, every connected component of the complement of every spanning tree meets at most one support (choose both representatives in a component if it meets two). Further, every subgraph with two edge-disjoint spanning trees meets at most one support. A path between distinct supports in the first tree can be avoided by a spanning tree of all of $`H`$: extend the second tree to a global spanning tree, keeping edges of the first tree off it. The path would then be a connector in the complement. In particular, if $`H`$ is 4-edge-connected, then $`q\le1`$ by the spanning-tree packing theorem.

## Quantitative obstruction and a sparse quotient

For a partition $`\mathcal P`$ of the vertices of $`H`$, let $`e_H(\mathcal P)`$ count edges between parts. Put
```math
D=\max_{\mathcal P}\bigl(2(|\mathcal P|-1)-e_H(\mathcal P)\bigr).
```
The maximum size of a union of two disjoint forests is $`2(|V(H)|-1)-D`$ by graphic matroid union. Indeed its rank formula minimizes $`2r_H(A)+|E(H)\setminus A|`$ over sets $`A`$ of edges. For the components $`\mathcal P`$ of $`A`$, the rank is $`|V(H)|-|\mathcal P|`$ and the second term is bounded below by $`e_H(\mathcal P)`$. Conversely for any partition take all its internal edges: the rank is at most $`|V(H)|-|\mathcal P|`$ and the second term equals the crossing count.

Of all optimal pairs of forests, maximize the size of the first. It is a spanning tree, since any edge between two of its components can be added if unused or transferred to it if used by the other forest. The second forest has exactly $`1+D`$ components. It gives at least $`\max(0,\lceil(q-1-D)/2\rceil)`$ reducing paths via the pairing, since a component can leave at most one mark unpaired. Thus $`D\ge q-1`$ in a smallest counterexample.

For $`q\ge2`$, choose a **coarsest** maximizing partition, meaning one with the fewest parts, and write $`p=|\mathcal P|`$. It has $`p\ge2`$ and at most $`2p-q-1`$ crossing edges. Every induced part contains two edge-disjoint spanning trees (trivial for a singleton): refining any one part into $`j`$ parts could not increase the deficiency, so its internal crossing count is at least $`2(j-1)`$ for every partition. Apply [Tutte](https://doi.org/10.1112/jlms/s1-36.1.221) and [Nash-Williams](https://doi.org/10.1112/jlms/s1-36.1.445). Consequently every part meets at most one support. A support with two ends in different parts still counts as a single support in this statement.

The quotient of this particular partition is simple and **every** subset of $`j\ge2`$ quotient vertices spans at most $`2j-3`$ edges. Otherwise merging the $`j`$ parts increases the deficiency, or preserves it while reducing the number of parts. In particular there can be no parallel quotient edges. If $`H`$ is 3-edge-connected, all quotient vertices have degree at least three. Since the total degree is at most $`4p-2q-2`$, at least $`2q+2`$ parts have boundary exactly three. These boundary sets need not be vertex-disjoint on the outside and this result does not show that such a partition is impossible.

Sources: [matroid partition rank, Corollary 24a](https://ir.cwi.nl/pub/10149/10149D.pdf); [Anto–Basavaraju](https://arxiv.org/abs/2211.07159) use path removal through two low-degree vertices for 2-degenerate graphs. Here the reserved tree lets us remove several pairs in the unrestricted problem and translates failure into a tree-packing and quotient constraint.

[Independent fixture checker](verify_reserved_tree_pairing.py).
