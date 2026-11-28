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

## A 3-edge-connectivity reduction

In fact any connected simple graph # Reserving a spanning tree to pair low-degree vertices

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
K`$ that is 3-edge-connected has, between any two specified distinct vertices, a simple path whose **edge** deletion leaves # Reserving a spanning tree to pair low-degree vertices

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
K`$ connected. Here is a reduction to the classical vertex-deletion theorem of Tutte, as stated by [Kawarabayashi–Lee–Reed–Wollan, p. 973](https://iuuk.mff.cuni.cz/~samal/DS/WeakerVersionOfLovasz.pdf).

Replace each vertex # Reserving a spanning tree to pair low-degree vertices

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
v`$ by a cycle of length # Reserving a spanning tree to pair low-degree vertices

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
d_K(v)`$, using one port for each incident edge. At a cut vertex, order the ports so that one port from each component of # Reserving a spanning tree to pair low-degree vertices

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
K-v`$ occurs first, then another from each component in the same order, then the remaining ports. Each such component has at least three ports by 3-edge-connectivity. Any bipartition of the components into two nonempty groups gives at least four transitions along this cycle: the first two rounds each have an internal transition, and the transitions between consecutive rounds and back around the cycle supply at least two more if their first and last labels differ. Equivalently the cyclic subsequence of just the first two rounds repeats a nonconstant word and has at least four transitions; reinserting other ports cannot reduce that number.

The expanded graph is cubic and 3-edge-connected. A cut of size at most two cannot split two vertex cycles, since splitting one already uses at least two cycle edges. If it splits none, it gives the same cut in # Reserving a spanning tree to pair low-degree vertices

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
K`$. If it splits just the cycle at # Reserving a spanning tree to pair low-degree vertices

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
v`$, no edge between cycles can cross. The other vertex cycles then split into unions of components of # Reserving a spanning tree to pair low-degree vertices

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
K-v`$, with each group nonempty because every port of the divided cycle has an external edge on its side. The chosen order forces at least four cut edges, a contradiction. This is a cut-vertex-safe version of the cyclic expansion used, for example, by [Hörsch–Szigeti](https://pagesperso.g-scop.grenoble-inp.fr/~szigetiz/OCG/franknumber13.pdf).

A simple cubic 3-edge-connected graph is 3-vertex-connected. A one-vertex separator would need at least three incident edges to each side. For a separator # Reserving a spanning tree to pair low-degree vertices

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
\{a,b\}`$ of size two, each component of its complement has boundary at least three. Thus there are exactly two components, # Reserving a spanning tree to pair low-degree vertices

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
a,b`$ are nonadjacent, and each component receives exactly three edges. If all three come from just one separator vertex, the graph was disconnected. Otherwise some component receives two edges from one separator vertex and one from the other. Adding the vertex that sends two edges to that component gives a cut of size two, also impossible.

Apply Tutte to any ports representing the two specified vertices. The resulting induced path has a connected nonempty complement after vertex deletion. Since the expanded graph is cubic and the path is induced, every vertex on the path has at least one incident edge to the complement. Thus deleting just the path edges also leaves a connected graph. Identify each vertex cycle back to a vertex. The image of the connected remaining graph is connected and misses all original edges used by the projected path. Loop-erasing the projected walk gives a simple path using a subset of those edges, so deleting it also preserves connectivity.

Consequently **every 3-edge-connected subgraph of the core meets at most one support**. Use such a path within the subgraph, then choose a spanning tree in the connected remainder and extend it to a spanning tree of the full core. The path is a connector avoiding that tree. In particular if # Reserving a spanning tree to pair low-degree vertices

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
q\ge2`$ the core has an edge cut of size at most two, improving the prior obstruction requiring failure of two-tree packing.

The same obstruction transfers to the coarsest quotient above. If a quotient simple path joins parts meeting different supports and its removal leaves the quotient connected, lift it inside each visited part using one of the two local spanning trees; use the other tree and a spanning tree in the quotient remainder to reserve global connectivity. The lift visits each part only once and hence is simple. Thus the quotient also cannot be 3-edge-connected if it meets two or more supports.

Sources: [matroid partition rank, Corollary 24a](https://ir.cwi.nl/pub/10149/10149D.pdf); [Anto–Basavaraju](https://arxiv.org/abs/2211.07159) use path removal through two low-degree vertices for 2-degenerate graphs. Here the reserved tree lets us remove several pairs in the unrestricted problem and translates failure into a tree-packing and quotient constraint.

[Independent fixture checker](verify_reserved_tree_pairing.py).
