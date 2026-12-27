# Keeping one copy at a time for tree chromatic Ramsey numbers

OpenAI Codex and Cinna Davis, 27 December 2026. Partial result for [Question 4 of Gyárfás, Riasanovsky and Sherman-Bennett](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=3). Tracking issue <https://github.com/1337isnot1337/solved-conjectures/issues/1732>.

## Statement

Let $`F`$ be a tree with $`k\ge2`$ edges whose non-leaves induce a path of $`s\ge0`$ edges. Form $`T`$ by adjoining $`r-2`$ new vertices to each edge of $`F`$, all distinct, where $`r\ge2`$. The host is any finite $`r`$-uniform hypergraph. Write $`t\ge1`$ for the number of edge labels. Vertex colors are proper if no edge has all its vertices the same color.

We prove that if the host contains no copy of $`T`$ with one edge label then it has a proper vertex coloring with at most

```math
 1+3t\left(k-1+\left\lfloor\frac{s(k-1)}2\right\rfloor\right)
```

colors. Thus the chromatic Ramsey threshold is at most one more. This gives a quadratic dependence on the length for loose paths and a bound linear in $`tk`$ for bounded spine length. Neither the number of leaves at a vertex nor the uniformity is bounded. The [earlier general result](https://github.com/1337isnot1337/solved-conjectures/blob/ff106c7528de1cbe04ed4e2b1add4d75f10939ec/results/gyarfas-tree-ramsey/PROOF.md) gives cubic dependence on $`k`$ in this setting. The [bounded-depth result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-tree-ramsey/HEIGHT.md) also gives the linear scale when the spine has bounded length. An absolute linear bound for every uniform tree remains open here.

## The construction order

Choose a direction along the path of non-leaves. Start at its first vertex, called the anchor. First add all pending edges to leaves at the anchor, one at a time, keeping the anchor fixed. Then add the next edge of the path and move the anchor to its other endpoint. Continue to the last non-leaf and add its leaf edges. In the uniform expansion each addition includes the new private vertices. All steps either **stay** or **move**. In particular, every new edge meets the existing copy in just the current anchor. The last step stays.

For $`s=0`$ all steps stay. Otherwise reversing the direction sends each moving step at position $`j`$ to a moving step at position $`k+1-j`$. The sum of $`j-1`$ over the moving steps in the two directions combined is $`s(k-1)`$, since each position contributes $`(j-1)+(k-j)`$. In particular the smaller sum is at most $`\lfloor s(k-1)/2\rfloor`$.

## Choosing the next vertex

We use the order-selection argument from the earlier general result. A vertex is free until permanently colored. During the construction one may forbid colors at free vertices, and require different colors on two free vertices by issuing an arc between them. Suppose a vertex $`x`$ issues $`D_x`$ arcs as tail and receives $`A_x`$ direct color prohibitions, with $`A_x+2D_x\le Q`$. Then $`1+Q`$ colors suffice.

Charge each new arc to its tail. While a directed cycle of arcs between free vertices still charged to their tails exists, transfer all charges on the cycle permanently to the heads of those arcs. This preserves all personal charge counts. There are only finitely many arcs, and no transferred arc is transferred again. Choose a sink of the remaining graph of untransferred arcs on free vertices. Any arc pointing from this vertex to a free vertex is now charged to that other vertex. Thus when a vertex $`x`$ is colored, earlier vertices pointing to it exclude at most $`D_x`$ colors, since they were charged to $`x`$ when colored and $`x`$ can hold at most as many charges as it has issued arcs. The arcs from $`x`$ to earlier vertices exclude at most another $`D_x`$. This proves the assertion even as new requests arrive.

## Processing an edge

For every free vertex $`x`$ and label keep one actual copy of an initial segment of our order, with its current anchor at $`x`$. Initially its length is zero and it consists only of $`x`$. Except for $`x`$, every vertex in this copy that has a color is protected by keeping that color unavailable at $`x`$. Every free vertex of the copy except $`x`$ has an inequality arc to or from $`x`$. These protections are permanent, including when a formerly free vertex is colored. They can include earlier arcs and bans, since the copies need not be disjoint from one another.

Process each host edge $`E`$ exactly once, as soon as just two of its vertices $`x,y`$ are free. For $`r=2`$ this happens initially. Process all edges at the current stage before choosing a vertex to color. The other $`r-2`$ vertices are the prefix. Pass over an edge if two prefix colors differ, or if $`x,y`$ are already required to differ. For a nonempty prefix with a single color $`c`$, also pass over it if either free vertex is already unable to use $`c`$ by a ban or an inequality with a colored vertex. Every edge passed over will be proper.

Use the label of $`E`$. By the protections, $`E`$ meets the copy at $`x`$ in just $`x`$, and likewise for $`y`$. In fact a prefix point of a copy would forbid its color at the corresponding anchor, and the presence of the other free vertex would force an inequality. We now perform one of two operations.

* If either copy wants a staying step, append $`E`$ to that copy, taking the other free vertex as the new leaf. Install the result at the same anchor.
* Otherwise both copies want to move. Choose a longer copy, breaking ties arbitrarily. Append $`E`$ to it by taking the other free vertex as the new anchor. Install the resulting copy **at the other vertex**, replacing the copy there. Retain the copy at the first vertex without its new edge.

The unmentioned $`r-2`$ vertices are private to this addition. Either operation increases the length of the copy at the installation vertex strictly. In particular a move may skip some positions there. A copy of length $`k`$ is excluded by hypothesis.

## Paying for protections

A copy of length $`j`$ has $`j`$ old prefixes, each using at most one color, and $`j+1`$ distinguished vertices, the images of the original vertices before expansion. One of the latter is the current free anchor. For each of the other $`j`$ distinguished vertices forbid its color if already colored, and issue an arc from the anchor to it otherwise. The charge in units of $`A_x+2D_x`$ is thus at most $`3j`$ for an installation after a move. After a stay, only the last prefix and the new leaf need protection. This costs at most three. These instructions always require the two free vertices of the processed edge to differ.

For each vertex and label every length from 1 through $`k-1`$ occurs as an installation length at most once. A length obtained by a move is a moving position of the fixed order. The total cost at that vertex and label is therefore at most

```math
 3\left(k-1+\sum_{j\ \mathrm{moving}}(j-1)\right).
```

Use the less costly direction and sum over the labels. The order-selection argument supplies the asserted coloring.
