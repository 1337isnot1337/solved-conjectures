# A finite test for bounded proper rainbow saturation and the trees of diameter at most four

OpenAI Codex and Cinna Davis, 27 December 2026

Andrew Lane and Natasha Morrison ask in [Question 5.8](https://arxiv.org/pdf/2409.15444v2#page=19) whether adjoining a single isolated edge to any fixed tree gives bounded proper rainbow saturation. We prove this for every tree of diameter at most four. We also give an explicit finite test that applies to any one tree, whatever its diameter. The general question in [issue 3131](https://github.com/1337isnot1337/solved-conjectures/issues/3131) remains open here.

Write $`G\Rightarrow H`$ if every proper edge-coloring of the finite simple graph $`G`$ has a rainbow copy of $`H`$. Incident edges have different colors, with no bound on the palette. A copy is a subgraph and is rainbow if its edges all have different colors. Following [Lane and Morrison](https://arxiv.org/pdf/2409.15444v2#page=1), we call $`G`$ saturated for $`H`$ when $`G\not\Rightarrow H`$ but $`G+e\Rightarrow H`$ for every missing edge $`e`$. Write $`\mathrm{sat}^*(n,H)`$ for the minimum number of edges of such a graph of order $`n`$. The enlarged graph may be recolored completely.

## A finite test

Let $`F`$ be any graph without isolated vertices, with $`t`$ vertices and $`b\ge1`$ edges. Set
```math
 H=F\sqcup K_2,\qquad B=t^2+2(t-1)b.
```

**Theorem 1.** Exactly one of the following holds.

1. For all $`n\ge2B+2`$, the saturation number equals a single integer at most $`B`$.
2. For every $`n`$, it is at least $`(n-1)/2`$.

We can decide which holds, and compute the integer in the first case, by considering graphs without isolated vertices having at most $`B`$ edges.

**Proof.** Suppose $`G`$ is saturated with at least two isolated vertices. Discard all isolated vertices to obtain $`A`$. Since $`H`$ has none, $`A`$ admits an avoiding proper coloring, and adding any of the following forces $`H`$.

* A missing edge within $`A`$.
* An edge from any vertex of $`A`$ to a new vertex.
* An edge on two new vertices.

Conversely, any such $`A`$ remains saturated on adding any number of isolated vertices.

Fix a proper coloring of $`A`$ avoiding a rainbow $`H`$. For any color $`c`$, color the last kind of new edge $`c`$. A rainbow $`H`$ must use it. Deleting its component gives a rainbow $`F`$ avoiding $`c`$. All edges of color $`c`$ meet this copy, so this matching has at most $`t`$ edges.

For any $`x\in V(A)`$, add a new leaf at $`x`$ in a fresh color. A rainbow $`H`$ must use the new edge. Apart from its two ends, it uses $`t`$ vertices. The other edges of the copy have $`b`$ colors. If $`d_A(x)>t+b`$, properness supplies an old edge from $`x`$ going outside those vertices and avoiding those colors. It could replace the new edge, a contradiction. Thus $`\Delta(A)\le t+b`$.

Now fix any rainbow $`F`$ in the coloring. At most $`t(t+b)-b`$ edges meet its vertex set, since its own edges were counted twice in the degree sum. All other edges have one of its $`b`$ colors, with at most $`t-1`$ further occurrences per color. This gives $`e(A)\le B`$.

The tests are finite because colorings up to renaming are partitions of the edge set. If no such $`A`$ exists, every saturated graph has at most one isolated vertex. Otherwise minimize $`e(A)`$ among the graphs passing the tests. Each has at most $`2B`$ vertices. For $`n\ge2B+2`$ the minimizer extends to order $`n`$ and any saturated graph with fewer than two isolated vertices has more than $`B`$ edges. This proves the assertion.

## A construction criterion

Write $`A_x`$ for $`A`$ with one new leaf at $`x`$. To prove boundedness, it suffices to find a finite graph $`A`$ with
```math
 A\not\Rightarrow H,\qquad A\sqcup K_2\Rightarrow H,
 \qquad \text{and for each }x\in V(A),\quad
 A_x\Rightarrow H\ \text{ or }\ A-x\Rightarrow F.
```

Indeed, start with $`A`$ and isolated vertices and take any maximal supergraph on these vertices that still admits an avoiding proper coloring. No two of the new vertices can be joined. At an old vertex $`x`$ with the first alternative, no edge to a new vertex is possible. In the second alternative take a rainbow $`F`$ in $`A-x`$ in an avoiding coloring of the supergraph. There can be at most $`b`$ edges from $`x`$ to new vertices, as each must use a color of this copy. This bounds the size of the saturated supergraph independently of its order.

We will often show $`A\sqcup K_2\Rightarrow H`$ by finding a rainbow $`F`$ in $`A`$ avoiding any prescribed color $`c`$. The color may be one already used. In a fixed proper coloring we use the term *list* for the colors on edges to a specified set of private leaves. To meet demands of $`m_i`$ leaves at different vertices with pairwise different colors, it suffices that every subfamily of the available lists has union of size at least the sum of its demands. This is Hall's theorem with $`m_i`$ copies of each list.

## The first constructions

**Theorem 2.** For each tree $`T`$ of diameter at most four, $`\mathrm{sat}^*(n,T\sqcup K_2)=O_T(1)`$.

A single vertex together with an edge has saturation number zero for $`n\ge3`$. For stars we can use [Lane and Morrison, Theorem 4.3](https://arxiv.org/pdf/2409.15444v2#page=13). Henceforth take $`F=T`$ and $`H=T\sqcup K_2`$. Internal vertices are the vertices of degree at least two.

First suppose the internal vertices of $`T`$ induce a star with center $`v`$ and $`k\in\{1,2\}`$ neighbors. Suppose that $`v`$ has $`r\ge1`$ leaf neighbors and each of the $`k`$ other internal vertices has a positive number of leaf neighbors. Write $`d`$ for the total number of leaves. This includes all double stars. We will handle $`k=2,\ r=0`$ separately.

Let $`A`$ consist of a clique on $`k+2`$ vertices, called hubs, with $`d`$ private leaves at each hub. In a proper coloring give every hub the same list of $`d`$ colors and give the clique edges distinct new colors. A copy of $`H`$ uses at least $`k+1`$ hubs for the internal vertices and one more for the isolated edge. All $`d`$ leaf edges and the isolated edge must therefore go to private leaves. They cannot all have different colors.

### Avoiding a prescribed color

In any proper coloring choose a star on $`k+1`$ hubs avoiding $`c`$, possible since the edges of color $`c`$ form a matching. Write $`x`$ for the center and $`z`$ for the unused hub. Delete from the chosen lists the star colors and $`c`$. The center retains at least $`d-1`$ colors. Each other list retains at least $`d-k`$.

For $`k=1`$, both lists have at least $`d-1`$ colors. For $`k=2`$, either of the two outer demands is at most $`d-2`$. If the pair of outer lists has too small a union, then $`r=1`$ and both lists equal some $`S`$ of size $`d-2`$. Each originally contained $`c`$ and the color of the opposite star edge. Thus for each outer hub $`i`$, edge $`iz`$ avoids $`S`$, $`c`$ and both star colors. The two choices of $`iz`$ have distinct colors. Choose one that leaves a color outside $`S`$ in the available center list, possible since that list has size at least $`d-1`$. Use this edge for one leaf, use the $`d-2`$ colors of $`S`$ for the remaining outer leaves and take the center leaf in the reserved color.

In all other cases every proper subfamily meets Hall's condition. If the whole union is short, it equals the available center list of size $`d-1`$. The original center list contained $`c`$, so $`xz`$ avoids all the available colors, the star colors and $`c`$. Use it for one center leaf and meet the reduced demands by Hall. This supplies $`T`$ avoiding $`c`$.

### Adding a leaf at a hub

If $`x`$ is the hub receiving the new leaf, first make it the center. Assign $`k`$ other hubs as outer vertices and reserve the remaining hub for the isolated edge. After deleting the star colors the center retains $`d+1`$ colors, each outer list at least $`d-k+1`$ and the last list at least $`d-k`$. The last demand is one. The total demand is $`d+1`$.

For $`k=1`$, the outer list alone has size $`d`$ and the last list is nonempty, which suffices. For $`k=2`$, each outer demand is at most $`d-2`$, and the two sum to at most $`d-1`$. The only possible failure is when $`r=1`$ and the three lists away from $`x`$ together have only $`d-1`$ available colors.

Suppose this failure occurs for all three choices of the pair of outer hubs. Call the other hubs $`i,j,l`$, and write $`\alpha_i`$ for the color of $`xi`$, and similarly for the others. For outer pair $`i,j`$, the original list at $`i`$ must contain $`\alpha_j`$, and removing it gives the same set as removing $`\alpha_i`$ at $`j`$. Varying the pair shows that the original list at each $`i`$ has the form
```math
 S\cup\{\alpha_j,\alpha_l\},\qquad |S|=d-2,
```
with the same $`S`$ disjoint from all three link colors. Indeed each list contains the other two link colors, and equality after removal identifies the rest.

Use the path $`x,i,j`$ instead, with center $`i`$ and isolated edge at $`l`$. The color of $`ij`$ is outside $`S`$ and all three link colors by properness at $`i`$. After deleting the two path colors, $`x`$ retains at least $`d`$ colors, $`i`$ retains $`d`$, and $`j,l`$ each retain $`d-1`$. The demands at $`j,l`$ sum to at most $`d-1`$. Every proper subfamily now has enough colors, and the full union has at least $`d+1`$ since the list at $`i`$ contains $`\alpha_j`$ absent at $`x`$. Hall gives the desired copy.

Finally, on deleting one private leaf from $`A`$, use the other $`k+1`$ hubs for the star. With no prescribed color excluded, the center has $`d`$ available colors and each outer hub at least $`d-k+1`$, enough for all the outer demands together. This verifies the construction criterion.

## A center with several branches

The remaining trees have diameter four. Write $`k\ge2`$ for the number of internal neighbors of the center, $`r`$ for the number of its leaf neighbors and $`a_1,\ldots,a_k\ge1`$ for the leaf counts of its internal neighbors. Put
```math
 p=\sum_{i=1}^k a_i,\qquad D=k+r+p=e(T).
```
Here either $`r=0`$ or $`k\ge3`$. We need a vertex $`o`$ and $`k+1`$ hubs, each joined to $`o`$. Add $`D-1`$ private leaves at each hub. Finish the construction of $`A`$ as follows.

* If $`r=0`$, join the hubs in a clique and put no leaves at $`o`$.
* If $`r>0`$, add $`p+r-1`$ private leaves at $`o`$. For $`k=3`$ put a perfect matching on the four hubs. For $`k\ge4`$ put a cycle on the hubs. Every hub has a hub neighbor, and its degree among the hubs and $`o`$ is less than $`k`$.

### An avoiding coloring

Use a common palette of $`D`$ colors on all edges except those between hubs. Give the edges at $`o`$ distinct colors, then use at each hub all palette colors except its link color to $`o`$ for the private leaves. Give the edges between hubs distinct new colors.

Any copy of $`H`$ must use all but one of the $`k+2`$ nonprivate vertices for the internal vertices of $`T`$ and the remaining one for the isolated edge. Thus all leaf edges and the isolated edge run to private leaves. If $`r=0`$, the only role for $`o`$ is the center, since all the other roles need a private leaf. If $`r>0`$, only $`o`$ has at least $`k`$ nonprivate neighbors. In both cases the edges between hubs cannot occur in $`H`$. Its $`D+1`$ edges cannot be rainbow.

### Avoiding one color

Take any proper coloring and any color $`c`$. Use $`o`$ as center. Choose $`k`$ links to hubs and $`r`$ edges to private leaves at $`o`$, all avoiding $`c`$. This is possible since there is a spare hub and, when $`r>0`$, at least $`r+1`$ private leaves at $`o`$. Denote the unused hub by $`z`$.

Delete the chosen colors and $`c`$ from each selected hub list. Each retains at least
```math
 (D-1)-(k+r-1)-1=p-1
```
colors by properness on its link. The demands sum to $`p`$, with every proper subfamily needing at most $`p-1`$. The only difficulty is when all available lists equal the same $`S`$ of size $`p-1`$. In that case all deletions in the bound were necessary. In particular, each original list contains $`c`$ and every chosen color except that of its own link.

Choose a selected hub $`i`$ adjacent to $`z`$. The color of $`iz`$ is outside $`S`$ and avoids all the excluded colors by properness at $`i`$. Use this edge for one of the leaves at $`i`$, then the colors of $`S`$ for the other $`p-1`$ leaves.

### The vertices that can receive new edges

After deleting any one private leaf, we can still take $`o`$ for the center, with $`r`$ leaves there and $`k`$ hubs whose private lists are intact. There is no prescribed color to exclude, so the bound just proved is now $`p`$ available colors at each selected hub. This gives a rainbow $`T`$. When $`r=0`$, deleting $`o`$ also leaves a graph forcing $`T`$. Take one hub as center and the other $`k`$ for the branches. At each branch, at most $`k-1`$ of its private colors are lost, leaving at least $`p`$.

If a hub receives a new leaf, include it among the $`k`$ branches at $`o`$ and reserve the remaining hub for the isolated edge. Choose $`r`$ private leaves at $`o`$. After removing the $`k+r`$ colors already chosen, the enlarged list has at least $`p+1`$ colors, the other branch lists at least $`p`$ and the reserved list at least $`p-1`$. The total demand is $`p+1`$, and every proper subfamily demands at most $`p`$. The reserved hub needs only one, so Hall applies.

It remains to add a new leaf at $`o`$ when $`r>0`$. Choose any $`k`$ hubs for the branches, using their links to $`o`$. The private list at $`o`$ now has $`p+r`$ colors, all available. After removing the $`k`$ link colors, each branch retains at least $`p+r`$ colors and the reserved hub at least $`p+r-1`$. The total demand including the isolated edge is $`p+r+1`$. A failure requires that every available branch list equal the private list at $`o`$. Indeed, every proper subfamily has enough colors, as the reserved hub needs just one.

Such a failure cannot occur for two different choices of the reserved hub. Fix a branch hub common to both choices. For each failure its original private list must be the private list at $`o`$ together with the colors on the other $`k-1`$ chosen links. Those two sets of link colors differ, and all link colors are distinct and absent from the private list at $`o`$. Thus one choice works.

This verifies the construction criterion and completes the proof of Theorem 2. For these trees, Theorem 1 gives an eventual constant of at most $`t^2+2(t-1)^2`$, where $`t=|V(T)|`$. The proof gives no uniform answer for larger diameters.
