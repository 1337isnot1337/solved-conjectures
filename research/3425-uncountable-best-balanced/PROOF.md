# Best-balanced orientations of graphs of any cardinality

Nash-Williams [NW] proved in 1960 that every finite graph has an orientation that is well-balanced and smooth. A. Assem, M. A. Mahmoud and B. Miraftab [[AMM](https://arxiv.org/abs/2611.33366v1)] proved this for graphs with countably many edges. Whether it holds for all graphs is left open in [their Remark 9.9](https://arxiv.org/pdf/2611.33366v1#page=31). This note shows that it does, by a reduction to their theorem.

## 1. Statement

Graphs are multigraphs without loops. Vertex sets, degrees and sets of parallel edges may have any cardinality. We use the axiom of choice. For a set $`A`$ of vertices of a graph $`G`$ let $`\delta_G(A)`$ be the set of edges with exactly one end in $`A`$. If $`\varnothing\ne A\ne V(G)`$, this set is a *cut*. For an orientation $`D`$ of $`G`$ let $`\delta^+_D(A)`$ and $`\delta^-_D(A)`$ be the sets of arcs of $`D`$ that leave and enter $`A`$.

For vertices $`x\ne y`$ let $`\lambda_G(x,y)`$ be the largest number of edge-disjoint paths between $`x`$ and $`y`$, and $`\lambda_D(x,y)`$ the largest number of arc-disjoint directed paths from $`x`$ to $`y`$. By Menger's theorem these are the smallest cardinalities of $`\delta_G(A)`$ and of $`\delta^+_D(A)`$ over all $`A`$ with $`x\in A`$ and $`y\notin A`$, see [AMM, Lemma 2.2]. Let $`f(m)=\lfloor m/2\rfloor`$ for finite $`m`$, and $`f(\lambda)=\lambda`$ for infinite cardinals $`\lambda`$. The orientation $`D`$ is

* *well-balanced* if $`\lambda_D(x,y)\ge f(\lambda_G(x,y))`$ for all $`x\ne y`$,
* *smooth* if at every vertex of finite degree the out-degree and the in-degree differ by at most one,
* *two-way infinite* if every infinite cut of $`G`$ contains infinitely many arcs of $`D`$ in each direction.

**Theorem 1 ([AMM, Theorem 3]).** Let $`G`$ be a graph with countably many edges. Then $`G`$ has a smooth well-balanced orientation. If $`G`$ is 2-edge-connected, then $`G`$ has a smooth well-balanced orientation that is strongly connected and two-way infinite.

**Theorem 2.** Let $`G`$ be a graph of any cardinality.

1. $`G`$ has a smooth well-balanced orientation.
2. If $`G`$ is 2-edge-connected, then $`G`$ has a smooth well-balanced orientation $`D`$ with $`|\delta^+_D(A)|=|\delta^-_D(A)|=|\delta_G(A)|`$ for every infinite cut $`\delta_G(A)`$.

The first part answers the question in Remark 9.9. The second part shows that the two-way infinite property, which is not claimed there for more than countably many edges, can be obtained together with the first part. In particular, a vertex of infinite degree $`d`$ then has out-degree and in-degree $`d`$. If $`G`$ is $`2k`$-edge-connected for some $`k\ge1`$, then $`\lambda_D(x,y)\ge k`$ for all $`x\ne y`$. So $`G`$ has a smooth $`k`$-arc-connected orientation with this property at infinite cuts.

That every graph has a well-balanced orientation is known from [AMM] and the reduction of Pitz and Stegemann [[PS](https://arxiv.org/abs/2409.10378), Theorem 1.2]. They orient the parts of a decomposition into countable graphs separately. Different parts can share a vertex of finite degree, and the differences between out-degree and in-degree add up there. The remedy is to treat blocks first. In a block a vertex of finite degree is in one part only (Lemma 4). Where blocks meet, whole blocks can be reversed (Lemma 5).

## 2. Decompositions

A *bond* is a minimal cut, with respect to inclusion. In a connected graph $`G`$ a cut $`\delta_G(X)`$ is a bond if and only if $`X`$ and its complement induce connected subgraphs. Every cut contains a bond. A *bond-faithful decomposition* of a graph $`G`$ is a family $`(G_i)_{i\in I}`$ of subgraphs such that every edge of $`G`$ is in exactly one $`G_i`$, and every finite bond of a $`G_i`$ is a bond of $`G`$. By a theorem of Laviolette every graph has a bond-faithful decomposition into connected graphs $`G_i`$ with countably many vertices and edges ([La, Theorem 3], see [Th, Theorem 3] and [PS, Theorem 6.2]). We may omit all $`G_i`$ without edges.

**Lemma 3.** Let $`G`$ be a connected graph with a bond-faithful decomposition $`(G_i)_{i\in I}`$ into connected countable graphs. Let $`D_i`$ be a well-balanced orientation of $`G_i`$ for every $`i\in I`$. Then the union $`D`$ of all $`D_i`$ is a well-balanced orientation of $`G`$.

*Proof.* This is shown in the proof of [PS, Theorem 1.2]. We give a proof with cuts. Let $`x\ne y`$ be vertices and $`\lambda=\lambda_G(x,y)`$. Let $`A`$ be a set of vertices with $`x\in A`$ and $`y\notin A`$. We have to show that $`|\delta^+_D(A)|\ge f(\lambda)`$.

If $`\lambda\le\aleph_0`$, let $`F=\varnothing`$. If $`\lambda\gt\aleph_0`$, suppose that $`|\delta^+_D(A)|\lt\lambda`$, and let $`F`$ be the set of all edges of those $`G_i`$ for which $`D_i`$ has an arc in $`\delta^+_D(A)`$. Then $`|F|\le|\delta^+_D(A)|\cdot\aleph_0\lt\lambda`$. In both cases there is a path from $`x`$ to $`y`$ in $`G-F`$. We divide a walk from $`x`$ to $`y`$ in $`G-F`$ into maximal segments whose edges are in the same graph $`G_i`$. Let $`W`$ be a walk from $`x`$ to $`y`$ in $`G-F`$ with the smallest possible number of segments. No two segments of $`W`$ belong to the same $`G_i`$. Otherwise we could replace the part of $`W`$ from the beginning of the first to the end of the second one by a walk in the connected graph $`G_i`$, which has no edge in $`F`$, and get fewer segments.

There is a segment of $`W`$ from a vertex $`u\in A`$ to a vertex $`v\notin A`$. Let $`G_i`$ be its graph. We claim that

```math
\lambda_{G_i}(u,v)\ge\min(\lambda,\aleph_0).
```

Suppose not. Then $`\lambda_{G_i}(u,v)`$ is finite and smaller than $`\lambda`$. By Menger's theorem, a smallest cut of $`G_i`$ that separates $`u`$ from $`v`$ has $`\lambda_{G_i}(u,v)`$ edges, and it contains a bond $`B`$ of $`G_i`$ that separates $`u`$ from $`v`$. So $`B`$ is a bond of $`G`$, say $`B=\delta_G(X)`$. The set $`X\cap V(G_i)`$ defines the cut $`B`$ in the connected graph $`G_i`$. So $`B`$ separates $`u`$ from $`v`$ in $`G`$. The parts of $`W`$ from $`x`$ to $`u`$ and from $`v`$ to $`y`$ contain no edges of $`G_i`$, hence no edges of $`B`$. So $`B`$ separates $`x`$ from $`y`$ in $`G`$, and $`|B|\lt\lambda`$, a contradiction.

As $`D_i`$ is well-balanced, it has at least $`f(\min(\lambda,\aleph_0))`$ arc-disjoint directed paths from $`u`$ to $`v`$, and each of them has an arc in $`\delta^+_D(A)`$. If $`\lambda\le\aleph_0`$, this proves the lemma. If $`\lambda\gt\aleph_0`$, then $`D_i`$ has an arc in $`\delta^+_D(A)`$. But then the edges of $`G_i`$ are in $`F`$, a contradiction, since $`W`$ uses an edge of $`G_i`$. ∎

## 3. Blocks

A *block* of a graph is a maximal connected subgraph that has an edge and no cutvertex. Every edge is in exactly one block, and two blocks have at most one common vertex.

**Lemma 4.** Let $`B`$ be a block with a bond-faithful decomposition $`(B_i)_{i\in I}`$ into connected graphs that have an edge.

1. If a vertex $`v`$ has finite degree in $`B`$, then all edges of $`B`$ at $`v`$ are in the same $`B_i`$.
2. If $`B`$ is a block of a 2-edge-connected graph $`G`$, then every $`B_i`$ is 2-edge-connected.

*Proof.* (1) Let $`B_i`$ contain an edge at $`v`$. The cut $`\delta_{B_i}(\{v\})`$ of $`B_i`$ is finite and not empty. It contains a bond $`C`$ of $`B_i`$, which is a bond of $`B`$. As $`B`$ has no cutvertex, $`B-v`$ is connected, so $`\delta_B(\{v\})`$ is a bond of $`B`$ too. Since $`C\subseteq\delta_B(\{v\})`$ and bonds are minimal cuts, $`C=\delta_B(\{v\})`$. So all edges of $`B`$ at $`v`$ are in $`B_i`$.

(2) Suppose that $`\{e\}`$ is a cut of some $`B_i`$. It is a finite bond of $`B_i`$, hence a bond of $`B`$. So $`B-e`$ is not connected. A path in $`G-e`$ between the ends of $`e`$ would be contained in $`B`$. So $`\{e\}`$ is a cut of $`G`$, a contradiction. ∎

**Lemma 5.** Let $`G`$ be a connected graph, and let $`D_B`$ be a smooth well-balanced orientation of $`B`$ for every block $`B`$ of $`G`$. For each block $`B`$ let $`D'_B`$ be $`D_B`$ or the orientation obtained from $`D_B`$ by reversing all arcs. These choices can be made so that the union $`D`$ of all $`D'_B`$ is a smooth well-balanced orientation of $`G`$.

*Proof.* First we show that $`D`$ is well-balanced for all choices. If all arcs of $`D_B`$ are reversed, the orientation remains well-balanced, because $`\lambda_{D_B}(y,x)\ge f(\lambda_B(x,y))`$. Let $`x\ne y`$ be vertices of $`G`$. There are distinct blocks $`B_1,\dots,B_n`$ and distinct vertices $`x=x_0,x_1,\dots,x_n=y`$ such that $`x_{j-1},x_j\in V(B_j)`$ for all $`j`$, and every path from $`x`$ to $`y`$ passes through $`x_0,x_1,\dots,x_n`$ in this order and is contained in $`B_1\cup\dots\cup B_n`$. So $`\lambda_{B_j}(x_{j-1},x_j)\ge\lambda_G(x,y)`$ for all $`j`$. Hence each $`D'_{B_j}`$ has $`f(\lambda_G(x,y))`$ arc-disjoint directed paths from $`x_{j-1}`$ to $`x_j`$. As the blocks have no common edges and $`B_j`$ meets $`B_{j+1}`$ only in $`x_j`$, we can join these paths to $`f(\lambda_G(x,y))`$ arc-disjoint directed paths from $`x`$ to $`y`$.

It remains to make $`D`$ smooth. We may assume that $`G`$ has an edge. The blocks and cutvertices of $`G`$ form a tree $`T`$, in which a block is adjacent to the cutvertices it contains. Choose a block $`R`$ as the root of $`T`$ and let $`D'_R=D_R`$. In $`T`$ every cutvertex $`v`$ is adjacent to one block that is closer to $`R`$ than $`v`$, and the other blocks at $`v`$ are its children. Every block other than $`R`$ is a child of exactly one cutvertex. We make the choices for the blocks in the order of their distance from $`R`$. Suppose that $`D'_B`$ has been chosen for the block $`B`$ at $`v`$ that is closer to $`R`$, and consider the children of $`v`$.

If $`v`$ has infinite degree in $`G`$, let $`D'_C=D_C`$ for all children $`C`$. If the degree of $`v`$ is finite, then $`v`$ has finitely many children $`C_1,\dots,C_m`$. Let $`\varepsilon_0`$ be the out-degree minus the in-degree of $`v`$ in $`D'_B`$, and $`\varepsilon_j`$ the same difference in $`D_{C_j}`$. These numbers are $`-1`$, $`0`$ or $`1`$, because the orientations are smooth. If we reverse all arcs of $`D_{C_j}`$, then $`\varepsilon_j`$ changes its sign. So we can choose signs $`s_1,\dots,s_m`$ one after the other such that all sums $`\varepsilon_0+s_1\varepsilon_1+\dots+s_j\varepsilon_j`$ are $`-1`$, $`0`$ or $`1`$. We reverse $`D_{C_j}`$ if $`s_j=-1`$. The choices for the children of different cutvertices do not affect each other. In the end every cutvertex of finite degree satisfies the condition for smoothness. A vertex that is not a cutvertex is in only one block, where the condition holds. ∎

*Proof of Theorem 2.* A union of smooth well-balanced orientations of the components of $`G`$ is a smooth well-balanced orientation of $`G`$. So let $`G`$ be connected.

For every block $`B`$ of $`G`$ choose a bond-faithful decomposition into connected graphs with countably many edges and at least one edge. Let $`(H_i)_{i\in I}`$ be the family of all graphs in these decompositions, for all blocks together. Every edge of $`G`$ is in exactly one $`H_i`$. By Theorem 1 each $`H_i`$ has a smooth well-balanced orientation $`D_i`$. For a block $`B`$ let $`D_B`$ be the union of the orientations $`D_i`$ of the graphs $`H_i\subseteq B`$. It is well-balanced by Lemma 3, and it is smooth by Lemma 4(1). So Lemma 5 gives a smooth well-balanced orientation $`D`$ of $`G`$. In $`D`$ each $`H_i`$ has the orientation $`D_i`$ or its reverse. This proves (1).

(2) Let $`G`$ be 2-edge-connected. By Lemma 4(2) and Theorem 1 we can choose all $`D_i`$ strongly connected and two-way infinite. The reverse orientations have the same properties. Let $`\delta_G(A)`$ be a cut with an infinite number $`\kappa`$ of edges. Let $`J`$ be the set of all $`i\in I`$ for which the set $`E_i=\delta_G(A)\cap E(H_i)`$ is not empty. For $`i\in J`$ the set $`E_i`$ is a cut of $`H_i`$. So $`E_i`$ contains an arc of $`D`$ in each direction, and infinitely many if $`E_i`$ is infinite. If $`J`$ is finite, then some $`E_i`$ is infinite, and $`\kappa=\aleph_0`$ because all $`E_i`$ are countable. So $`\delta_G(A)`$ has $`\aleph_0`$ arcs in each direction. If $`J`$ is infinite, then $`|J|\le\kappa\le|J|\cdot\aleph_0=|J|`$, and $`\delta_G(A)`$ has at least $`|J|=\kappa`$ arcs in each direction. ∎

## 4. Remarks

* Theorem 2 depends on Theorem 1, which is the main result of the preprint [AMM] of November 2026. We have not checked its proof. Lemmas 3 to 5 do not depend on it. They show that Theorem 2 holds for all graphs if Theorem 1 does.
* Laviolette states his theorem for graphs, Thomassen for graphs with parallel edges. The case of blocks with arbitrary sets of parallel edges also follows from the case of simple graphs. Let $`B`$ be a block with at least two edges, and let $`B'`$ be the simple graph obtained by subdividing every edge once. It is a block, so by Lemma 4(1) both edges at a subdividing vertex are in the same part of a bond-faithful decomposition of $`B'`$. So the parts are subdivisions of subgraphs $`B_i`$ of $`B`$. A finite bond of $`B_i`$ gives a bond of the subdivision if we choose one of the two halves of each edge. This is a bond of $`B'`$, and it gives a bond of $`B`$.

## References

* [AMM] A. Assem, M. A. Mahmoud, B. Miraftab, *Nash-Williams' orientation theorems for infinite graphs*, [arXiv:2611.33366v1](https://arxiv.org/abs/2611.33366v1), 24 November 2026.
* [La] F. Laviolette, *Decompositions of infinite graphs: I — bond-faithful decompositions*, J. Combin. Theory Ser. B 94 (2005), 259–277.
* [NW] C. St. J. A. Nash-Williams, *On orientations, connectivity and odd-vertex-pairings in finite graphs*, Canad. J. Math. 12 (1960), 555–567.
* [PS] M. Pitz, J. Stegemann, *The strong Nash-Williams orientation theorem for rayless graphs*, J. Graph Theory (2026), [arXiv:2409.10378](https://arxiv.org/abs/2409.10378).
* [Th] C. Thomassen, *Nash-Williams' cycle-decomposition theorem*, Combinatorica 37 (2017), 1027–1037.
