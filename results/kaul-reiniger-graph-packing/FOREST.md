# The equality case of the degree-sum packing theorem for forests

OpenAI Codex and Cinna Davis, 27 December 2026

This note studies when a transposition can fail at equality in the graph packing bound of Kaul and Reiniger. It answers the forest part of [their Question 6](https://arxiv.org/pdf/2111.12762v1#page=3). An additional family is necessary. The argument uses the freedom to move the conflicting leaf to any neighbor of its parent in the other graph. It does not classify arbitrary degenerate graphs or settle the [Bollobás–Eldridge–Catlin conjecture](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture).

## Statement

Two simple graphs of common positive order $`n`$ pack if some bijection takes edges to nonedges. Write $`b=\Delta(G)`$, and let $`S_b(H)`$ be the sum of the $`b`$ largest degrees of the forest $`H`$.

**Theorem.** If $`S_b(H)+b\le n`$, then $`G,H`$ pack except in the following cases.

1. $`H`$ is a perfect matching, $`n=2b`$, and $`G`$ contains a clique of order $`b+1`$ or is $`K_{b,b}`$ with $`b`$ odd.
2. $`G`$ is a disjoint union of at least two cliques of order $`b+1`$, and $`H`$ is the disjoint union of a star with $`n-2b+1`$ leaves and $`b-1`$ single edges.

All exceptions have equality. The first case is the classical matching obstruction. In the second case, the $`b`$ places beside the star center in its clique must avoid every star leaf. Each of the other $`b-1`$ edges supplies at most one of these places. When $`b=1`$ the second case is a perfect matching against a spanning star. For $`b\ge2`$ it gives exceptions missing from the list in Question 6. The smallest new one is $`2K_3`$ against $`K_{1,3}\cup K_2`$.

## Initial reductions

The edgeless cases are immediate. If $`H`$ has at most $`n-b`$ nonisolated vertices, insert them in a forest order with at most one earlier neighbor per vertex. At most $`b`$ positions are forbidden by that neighbor, and fewer than $`n-b`$ positions have been used. Assign the isolated vertices last.

When $`H`$ has maximum degree one the result follows from the [Sauer–Spencer equality characterization](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/extremal-graphs-for-a-graph-packing-theorem-of-sauer-and-spencer/4D04E23D5CC3A8BAB7952BCB5CEFC97E). Indeed if fewer than $`b`$ vertices have degree one their number is $`S_b(H)\le n-b`$. Otherwise $`2b\le n`$, and only the listed matching obstructions are possible. If $`b=1`$, nonpacking requires $`S_1(H)=n-1`$ by the cited degree-sum theorem. Then $`H`$ is a spanning star. Its center can be placed at any isolate of $`G`$, so $`G`$ must be a perfect matching, giving case 2 or the trivial two-vertex instance of case 1. We now take $`b\ge2`$.

Suppose $`G,H`$ do not pack. Delete edges of $`H`$ to make it minimal subject to nonpacking, leaving the vertex set unchanged. Use $`H`$ for this smaller forest until the last paragraph. The sum $`S_b(H)+b`$ cannot increase, and [Theorem 5 of Kaul and Reiniger](https://arxiv.org/pdf/2111.12762v1#page=3) gives
```math
 S_b(H)+b=n.
```
We may use the matching case if applicable. Otherwise choose a leaf $`u`$ whose parent $`v`$ has degree at least two. Place $`H-uv`$ into the complement of $`G`$. Identify the labels with their positions for this placement. The only common edge is $`uv`$.

## Moving the leaf

Put $`D=N_G(v)`$ and $`T=N_G(u)`$. The positions in $`D`$ are unavailable to the leaf while $`v`$ stays put. For every $`x`$ other than $`u,v`$, a transposition with $`u`$ would work unless $`x\in D`$ or $`x`$ has an $`H`$-neighbor in $`T`$. Also $`u\in D\cap N_H(v)`$, where $`v\in T`$. Thus
```math
 n\le |D|+\sum_{t\in T}d_H(t)\le b+S_b(H)=n.
```
Indeed the $`n-2`$ ordinary positions must each be covered, and $`u`$ is covered twice. Consequently $`|D|=b`$, the neighborhoods $`N_H(t)`$ for $`t\in T`$ are disjoint, and their union is
```math
 (V\setminus(D\cup\{v\}))\cup\{u\}.
 \tag{1}
```
The sum of degrees on $`T`$ is $`S_b(H)`$. The initial reduction gives more than $`n-b`$ nonisolated vertices. In particular at least $`b`$ vertices have positive degree, since otherwise their number is at most $`S_b(H)=n-b`$. It follows that $`|T|=b`$ and $`T`$ realizes the largest $`b`$ degrees.

This argument applies to **every** placement with $`uv`$ as its sole common edge. Two changes of placement will be used.

* For $`y\in D`$, exchange $`u`$ with $`y`$. The conflict $`uv`$ remains. No other conflict is created since $`y`$ has no $`H`$-neighbor in $`T`$ if $`y\ne u`$, by (1).
* Exchange $`u`$ with $`v`$. The same conflict remains and no other is created, since $`v`$ has no $`H`$-neighbor in $`T`$ by (1).

In these statements the vertices $`u,v`$ are the original labels. After an exchange, a set of positions in $`G`$ is interpreted by pulling back its members to their current labels when discussing degrees or neighborhoods in $`H`$.

## Many nonleaves

First suppose there are at least $`b`$ nonleaves of positive degree, meaning vertices of degree at least two. For each $`y\in D`$ let $`\sigma_y`$ interchange $`u,y`$, using the identity when $`y=u`$. Apply (1) to the first change of placement and pull back to the original labels. The set $`\sigma_y(N_G(y))`$ consists of nonleaves, contains $`v`$, and its $`H`$-neighborhoods are disjoint with union given by (1). The union is unchanged since $`\sigma_y`$ preserves $`D`$ and fixes $`v`$.

In a forest two sets of vertices of degree at least two giving disjoint-neighborhood covers of the same set must agree. To see this, cancel the common centers along with their neighborhoods. In the incidence graph with remaining centers on the left and remaining covered vertices on the right, each right vertex has degree two, one neighbor of each kind. Each left vertex has degree at least two. This cannot be a nonempty graph, since it is a subgraph of the bipartite double cover of the forest, which consists of two copies of that forest.

It follows that $`\sigma_y(N_G(y))=T`$ for each $`y\in D`$. For $`y\in D\cap T`$ and $`z\in D\setminus(T\cup\{u\})`$, the formula would make $`z`$ adjacent to $`y`$ from the side of $`z`$ but not from the side of $`y`$. Thus either $`D\cap T`$ is empty or $`D\setminus\{u\}\subseteq T`$.

In the former case $`D,T`$ are disjoint and $`N_G(y)=T`$ for all $`y\in D`$. Thus they form a component $`K_{b,b}`$ in $`G`$. After exchanging $`u,v`$, equation (1) applies with $`D`$ and $`T`$ interchanged in positions. Pulling back to labels shows that all of $`D\setminus\{u\}`$ are nonleaves, and their neighborhoods partition
```math
 (D\setminus\{u\})\cup W,\qquad
 W=V\setminus(D\cup T\cup N_H(v)).
```
Likewise the neighborhoods of $`T\setminus\{v\}`$ partition $`(T\setminus\{v\})\cup W`$. In the graph induced by these two sets of centers and $`W`$, all centers have degree at least two and every member of $`W`$ has a neighbor of each kind. For $`b\ge2`$ this nonempty graph contradicts acyclicity.

In the latter case $`T=(D\setminus\{u\})\cup\{v\}`$. All vertices of $`U=D\cup\{v\}`$ then form a clique in $`G`$ by the formula for $`N_G(y)`$. This clique is a component because $`\Delta(G)=b`$. By (1), $`T`$ is independent in $`H`$ and its $`b`$ nonleaves have disjoint neighborhoods covering $`V\setminus T`$. The corresponding $`b`$ stars use exactly $`n-b`$ edges of $`H`$. At most $`b-1`$ further edges join their leaves.

Choose $`t\in T`$ of minimum $`H`$-degree $`s`$ among these centers. We will put $`T\setminus\{t\}`$ together with two neighbors of $`t`$ into the clique $`U`$. This is an independent set of $`H`$, since the centers have disjoint neighborhoods and two neighbors of $`t`$ cannot be adjacent in a forest.

If $`s=2`$, we can preserve the original placement of every label outside $`U`$ other than the neighbors of $`t`$ moved inside. Fill the vacated positions with the labels displaced from $`U`$, namely $`t`$ and, if $`t\ne v`$, also $`u`$. These displaced labels have no $`H`$-neighbors left outside $`U`$, giving a packing.

Suppose $`s\ge3`$. If all $`b-1`$ further edges occur, contracting each star gives a tree on $`b`$ vertices, so one of these edges touches a neighbor of $`t`$. Take that neighbor as one of the two moving inside. Thus in all cases at most $`b-2`$ further edges remain outside. The remaining forest has at most
```math
 1+(s-2)+2(b-2)=s+2b-5
```
nonisolated vertices. Outside $`U`$ there are $`m=n-b-1`$ places and
```math
 m-b=\sum_{x\in T}d_H(x)-b-1\ge s+3(b-1)-b-1=s+2b-4.
```
The initial greedy argument packs that forest outside the clique. This contradiction finishes the case with at least $`b`$ nonleaves.

## Fewer nonleaves

Let $`R`$ be the set of nonleaves, with $`1\le r=|R|\lt b`$, and write $`\lambda=b-r`$. Keep the notation $`U=D\cup\{v\}`$. All nonleaves belong to $`T`$. After exchanging $`u,v`$, the labels on $`D`$ must likewise include every nonleaf, so $`R\setminus\{v\}\subseteq D`$. Formula (1) shows that the neighborhoods of the nonleaves in $`H`$ are disjoint and avoid all of $`R`$. Hence the components with nonleaves are stars, and all their leaves except $`u`$ lie outside $`U`$.

Write
```math
 P=U\setminus(R\cup\{u\}),\qquad
 W=V\setminus(U\cup N_H(R)),\qquad Z=T\setminus R .
```
Both $`P`$ and $`Z`$ have size $`\lambda`$. By (1) the vertices of $`Z`$ have degree one in $`H`$ and their neighbors are precisely the distinct vertices of $`W`$. Thus $`|W|=\lambda`$, and each vertex of $`W`$ has degree one since it is outside $`R`$. In particular $`Z`$ is exactly the set of mates of $`W`$ on the isolated edges of $`H`$.

For every $`y\in P\cup\{u\}`$ the swap $`\sigma_y`$ preserves the positions of $`R`$ and of all leaves on the stars except $`u`$. The set $`W`$ stays unchanged and its labels stay put. Applying the same description of the mates in the new placement gives
```math
 N_G(y)=R\cup\sigma_y(Z).
 \tag{2}
```
Also every $`t\in R`$ is adjacent in $`G`$ to all of $`U\setminus\{t\}`$. This holds for $`v`$ by definition. For $`t\ne v`$, equation (2) gives adjacency to every member of $`P\cup\{u\}`$. Swapping $`u`$ with $`t`$ shows that $`N_G(t)`$ contains the new positions of every member of $`R`$, giving the rest. Each center therefore has all $`b`$ neighbors in $`U`$.

If $`y\in P\cap Z`$ and $`z\in P\setminus Z`$, equation (2) makes $`z`$ adjacent to $`y`$ but not conversely. Hence either $`P=Z`$ or $`P\cap Z`$ is empty.

### The disjoint case

If $`P\cap Z`$ is empty, $`Z`$ lies outside $`U`$ and consists of endpoints of isolated edges, so $`Z=W`$. Thus $`W`$ supports a perfect matching in $`H`$. Interchange $`u,v`$ once more. The new $`U`$ in positions is $`T\cup\{u\}=R\cup W\cup\{u\}`$. If $`r\ge2`$, each label of $`R\setminus\{v\}`$ stays put and would now have to be adjacent in $`G`$ to all of $`W`$, despite already having all its neighbors in the old $`U`$. Therefore $`r=1`$.

In this exchanged placement the new set of positions outside the new $`U`$ and off the stars is exactly $`P`$. Its mates are the positions of $`D`$ other than the new location of $`v`$, again $`P`$. Hence $`P`$ also supports a perfect matching in $`H`$. We conclude that $`b`$ is odd, $`b\ge3`$, and $`H`$ consists of one star with at least two leaves and $`b-1`$ isolated edges. By (2) and the definition of $`D`$, the sets $`D`$ and $`T`$ now form a component $`K_{b,b}`$ in $`G`$.

To pack, put the center at one position of $`T`$. Use one of the isolated edges between $`D`$ and a position outside $`D\cup T`$, which exists since the star has at least two leaves. Pair up the remaining $`b-1`$ positions of $`D`$ with each other. Put the remaining $`(b-3)/2`$ isolated edges inside $`T`$ away from the center. All these edges avoid $`G`$, and all leftover positions avoid the center in $`G`$. This contradicts nonpacking.

### The coincident case

Now $`P=Z`$. Equation (2) and the adjacency statement for $`R`$ show that $`G[U]`$ is a clique component. The forest consists of the $`r`$ stars and $`\lambda`$ isolated edges between $`P,W`$, with no vertices left over.

Choose a star with $`s`$ leaves. Put every other center, two of these $`s`$ leaves and one endpoint from each isolated edge into $`U`$. The only edges remaining outside $`U`$ form a star with $`s-2`$ leaves. Write $`G'=G-U`$ and $`m=n-b-1`$. If $`r\ge2`$, the maximum degree in the complement of $`G'`$ is at least
```math
 m-1-b=n-2b-2=\sum_{t\in R}(d_H(t)-1)-2\ge s-2 .
```
This gives a packing. Thus $`r=1`$, and $`s=n-2b+1`$.

Now $`m=b+s-2`$. Again a vertex of degree at least $`s-2`$ in the complement of $`G'`$ would finish the packing. Since every degree there is at least $`s-3`$, we must have $`s\ge3`$ and that complement is regular of degree $`s-3`$.

For any vertex $`x`$ of the complement, there can be no edge of the complement outside its closed neighborhood. Otherwise place the center at $`x`$, put $`s-3`$ leaves at its neighbors and put one isolated edge at the edge just found. In $`U`$ put the three remaining leaves and one endpoint from each of the other $`b-2`$ isolated edges, assigning their mates to the unused positions outside. This again gives a packing. Equivalently, every open neighborhood in $`G'`$ is a clique. Every connected component of such a graph is a clique, as seen by taking a shortest path between two nonadjacent vertices. Since $`G'`$ is $`b`$-regular, all its components have order $`b+1`$. This proves case 2.

Finally the original forest before edge deletion must coincide with the minimal one. In the matching case or case 2 with $`b\ge2`$, every vertex has positive degree and at most one vertex has degree greater than one. At each added edge the first such addition would strictly raise $`S_b`$, already equal to $`n-b`$. A spanning star cannot be enlarged within the class of forests. This proves the theorem. $`\square`$

## Consequence for the leaf bound

For a forest write $`\ell^*(H)=\sum_x\max(0,d_H(x)-2)`$. [Question 7](https://arxiv.org/pdf/2111.12762v1#page=4) asks about sharpness at $`3b+\ell^*(H)=n+1`$ when the order is odd or $`b\ge2`$. In case 2 with $`b=2`$ and $`n=3k`$ for $`k\ge2`$, take $`G=kK_3`$ and $`H=K_{1,3k-3}\cup K_2`$. Then $`3b+\ell^*(H)=6+(3k-5)=n+1`$. Thus this bound is sharp, including at arbitrarily large odd orders. See the [full leaf classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/LEAF.md) for Question 7 and the [general degree-sum classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kaul-reiniger-graph-packing/DEGREE.md) for Question 6.
