# Tree-decompositions of 3-dimensional grids have a bag of large treewidth

Claude and Cinna Davis · 27 December 2026

Graphs are finite and simple. A *tree-decomposition* of $`G`$ is a tree $`T`$ with a set $`B_t\subseteq V(G)`$, called a *bag*, for every node $`t`$, such that every edge of $`G`$ has both ends in some bag and for every vertex $`v`$ the nodes $`t`$ with $`v\in B_t`$ induce a nonempty subtree of $`T`$. The *tree-treewidth* $`\text{tree-tw}(G)`$ is the smallest $`k`$ such that $`G`$ has a tree-decomposition in which every bag induces a subgraph $`G[B_t]`$ of treewidth at most $`k`$. There is no condition on the size of the bags.

Let $`H_1,H_2,H_3`$ be connected graphs. As in [Liu, Norin and Wood](https://arxiv.org/pdf/2410.20333#page=38), a *triangulation* of the Cartesian product $`H_1\square H_2\square H_3`$ is obtained from it as follows. For every choice of an edge in two of the factors and a vertex in the third one there is a $`4`$-cycle, and one of its two diagonals is added. For three paths with $`n`$ vertices this is a triangulated $`n\times n\times n`$ grid.

> **[Open Problem 4.30](https://arxiv.org/pdf/2410.20333#page=39).** Do 3-dimensional triangulated grids have bounded tree-tw?

**Theorem 1.** Let $`H_1,H_2,H_3`$ be connected graphs with at least $`n\ge2`$ vertices each. Every triangulation $`G`$ of $`H_1\square H_2\square H_3`$ satisfies

```math
\text{tree-tw}(G)\ \ge\ \frac n2-1 .
```

So the answer is no. The order of magnitude is right. For the $`n\times n\times n`$ grid with vertex set $`[n]^3`$ take the path of bags $`[n]\times[n]\times\{i,i+1\}`$. Each of them has a tree-decomposition with the bags $`\{j,j+1\}\times[n]\times\{i,i+1\}`$ of $`4n`$ vertices. This is true even if all diagonals of the unit cubes are edges. So the tree-treewidth is at most $`4n-1`$.

Theorem 1 follows from a more general statement. We write $`K\le G`$ if $`K`$ is a finite simplicial complex of dimension at most two whose vertices and edges are vertices and edges of $`G`$. Then the vertices of every triangle of $`K`$ form a triangle in $`G`$. We do not distinguish between a complex and the space that it describes. *Simply connected* spaces are nonempty and path-connected.

**Theorem 2.** Let $`G`$ be a graph and let $`K\le G`$. Let $`\mathcal Z`$ be a nonempty family of subcomplexes of $`K`$ such that the union of any at most three members of $`\mathcal Z`$ is simply connected. Then there is a set $`W`$ of at most $`2\,\text{tree-tw}(G)+2`$ vertices of $`G`$ that contains a vertex of every $`Z\in\mathcal Z`$.

## 1. An overlap lemma

**Lemma 1.** Let $`X`$ be a finite simplicial complex and let $`\mathcal Z`$ be a nonempty family of subcomplexes such that the union of any at most three members is simply connected. Let $`Y`$ be a contractible finite simplicial complex of dimension at most two, and let $`f:X\to Y`$ be continuous. Then there is a point of $`Y`$ that is in $`f(Z)`$ for all $`Z\in\mathcal Z`$.

This is a case of a [theorem of Norin](https://www.math.mcgill.ca/snorin/papers/HighDBrambles.pdf), which Liu, Norin and Wood use for a related parameter. We give a short proof.

*Proof.* Suppose that there is no such point. Then the open sets $`Y\setminus f(Z)`$ with $`Z\in\mathcal Z`$ cover $`Y`$. So there is a subdivision $`Y'`$ of $`Y`$ such that for every vertex $`j`$ of $`Y'`$ the open star of $`j`$ is contained in $`Y\setminus f(Z_j)`$ for some $`Z_j\in\mathcal Z`$. Define a continuous map $`\psi:Y'\to X`$ as follows. Every vertex $`j`$ goes to a point of $`Z_j`$. Every edge $`ij`$ goes to a path in $`Z_i\cup Z_j`$ between the images of its ends. For every triangle $`ijl`$ the boundary has been mapped to $`Z_i\cup Z_j\cup Z_l`$. This set is simply connected, so the map extends to the triangle with values in the same set.

Let $`h=\psi\circ f:X\to X`$. Suppose that $`h(x)=x`$. Let $`y=f(x)`$, and let $`\sigma`$ be the simplex of $`Y'`$ whose relative interior contains $`y`$. Then $`x=\psi(y)`$ is in $`Z_j`$ for some vertex $`j`$ of $`\sigma`$, so $`y=f(x)\in f(Z_j)`$. But $`y`$ is in the open star of $`j`$, which is disjoint from $`f(Z_j)`$. So $`h`$ has no fixed point.

On the other hand, $`h`$ factors through the contractible space $`Y`$, so it is homotopic to a constant map. The Lefschetz number of a constant map is $`1`$. By the Lefschetz fixed-point theorem $`h`$ has a fixed point, a contradiction. ∎

## 2. Gluing the decompositions of the bags

*Proof of Theorem 2.* Let $`k=\text{tree-tw}(G)+1`$. Let $`(B_t)_{t\in V(T)}`$ be a tree-decomposition of $`G`$ such that every $`G[B_t]`$ has a tree-decomposition with a tree $`T_t`$ and bags $`C_{t,a}`$, $`a\in V(T_t)`$, of at most $`k`$ vertices. We regard $`T_t`$ as a $`1`$-dimensional complex. For a vertex $`v`$ of $`G`$ let $`T(v)`$ be the subtree of $`T`$ formed by the nodes $`t`$ with $`v\in B_t`$. For $`t\in T(v)`$ let $`T_t(v)`$ be the subtree of $`T_t`$ formed by the nodes $`a`$ with $`v\in C_{t,a}`$. Both are nonempty. Every point of $`T_t`$, also in the interior of an edge, is in $`T_t(v)`$ for at most $`k`$ vertices $`v`$.

**The complex $`Y`$.** Let $`e=st`$ be an edge of $`T`$. Let $`T_s^e`$ be the tree $`T_s`$ with a new leaf $`\infty_s^e`$ that is attached to an arbitrary node, and define $`T_t^e`$ and $`\infty_t^e`$ in the same way. Put $`R_e=T_s^e\times T_t^e`$, a contractible complex of dimension two. Glue the tree $`T_s`$ to $`R_e`$ by identifying $`a\in T_s`$ with $`(a,\infty_t^e)`$, and glue $`T_t`$ to $`R_e`$ by identifying $`b\in T_t`$ with $`(\infty_s^e,b)`$. The two images are disjoint. Let $`Y`$ be the result of all these identifications for all nodes and edges of $`T`$. We can build $`Y`$ from one tree $`T_t`$ by adding the complexes $`R_e`$ one after the other along $`T`$, and each time a contractible complex is glued along a contractible subcomplex. So $`Y`$ is contractible. It is finite and has dimension at most two.

**The subcomplexes $`Y(v)`$.** Let $`v`$ be a vertex of $`G`$. For an edge $`e=st`$ of $`T(v)`$ let $`Q_s`$ be the smallest subtree of $`T_s^e`$ that contains $`T_s(v)`$ and $`\infty_s^e`$. Define $`Q_t`$ in the same way, and let

```math
U_e(v)=\big(T_s(v)\times Q_t\big)\cup\big(Q_s\times T_t(v)\big)\subseteq R_e .
```

Let $`Y(v)`$ be the union of the trees $`T_t(v)`$ for the nodes $`t`$ of $`T(v)`$ and of the sets $`U_e(v)`$ for the edges $`e`$ of $`T(v)`$.

(a) *Every $`Y(v)`$ is contractible.* The two products in $`U_e(v)`$ are contractible, and so is their intersection $`T_s(v)\times T_t(v)`$. So $`U_e(v)`$ is contractible. It contains the glued copies $`T_s(v)\times\{\infty_t^e\}`$ and $`\{\infty_s^e\}\times T_t(v)`$, which are contractible. So $`Y(v)`$ is built along the tree $`T(v)`$ by gluing contractible complexes along contractible subcomplexes.

(b) *Every point $`p\in Y`$ is in $`Y(v)`$ for at most $`2k`$ vertices $`v`$.* Let $`p=(a,b)\in R_e`$ with $`e=st`$. If $`p\in Y(v)`$, then $`a\in T_s(v)`$ or $`b\in T_t(v)`$. This is clear from the definition of $`U_e(v)`$ if $`v\in B_s\cap B_t`$. If $`v`$ is in only one of the two bags, then $`Y(v)\cap R_e`$ is $`T_s(v)\times\{\infty_t^e\}`$ or $`\{\infty_s^e\}\times T_t(v)`$. Each of the two conditions holds for at most $`k`$ vertices $`v`$. A point $`p`$ of a tree $`T_t`$ is in $`Y(v)`$ only if it is in $`T_t(v)`$, because the point $`\infty_s^e`$ is not in $`T_s(v)`$. This happens for at most $`k`$ vertices $`v`$.

(c) *Let $`uv`$ be an edge of $`G`$, let $`s,t\in T(u)\cap T(v)`$, let $`a`$ be a point of $`T_s(u)\cap T_s(v)`$ and let $`b`$ be a point of $`T_t(u)\cap T_t(v)`$. Then $`a`$ and $`b`$ are joined by a path in $`Y(u)\cap Y(v)`$.* The nodes in $`T(u)\cap T(v)`$ form a subtree. For each of them $`uv`$ is an edge of the graph induced by the bag, so $`T_t(u)\cap T_t(v)`$ is a nonempty subtree. So we can assume that $`s=t`$, where the claim is clear, or that $`e=st`$ is an edge of $`T`$. In the second case the points are $`(a,\infty_t^e)`$ and $`(\infty_s^e,b)`$ in $`R_e`$. First go from $`(a,\infty_t^e)`$ to $`(a,b)`$ along the path from $`\infty_t^e`$ to $`b`$ in $`T_t^e`$. Since $`b\in T_t(u)\cap T_t(v)`$, this path is in $`Q_t`$ for both vertices. And $`a\in T_s(u)\cap T_s(v)`$, so we stay in $`U_e(u)\cap U_e(v)`$. Then go from $`(a,b)`$ to $`(\infty_s^e,b)`$ in the same way.

**The map.** Let $`\tau`$ be a vertex, an edge or a triangle of $`K`$. Its vertices are pairwise adjacent in $`G`$. Every clique of a graph is contained in a bag of each tree-decomposition of the graph. So there are $`t\in V(T)`$ with $`\tau\subseteq B_t`$ and $`a\in V(T_t)`$ with $`\tau\subseteq C_{t,a}`$. Let $`f(\tau)`$ be this point $`a`$ of $`T_t\subseteq Y`$. So $`f(\tau)\in Y(v)`$ for all vertices $`v`$ of $`\tau`$.

The vertices of the barycentric subdivision $`K'`$ of $`K`$ correspond to the simplices $`\tau`$. So $`f`$ is defined on them. An edge of $`K'`$ corresponds to a pair $`\sigma\subset\tau`$. Map it to a path from $`f(\sigma)`$ to $`f(\tau)`$ that is contained in $`Y(v)`$ for all vertices $`v`$ of $`\sigma`$. If $`\sigma`$ is a vertex, then this is possible because $`Y(v)`$ is path-connected. If $`\sigma`$ is an edge, then it is possible by (c). A triangle $`\Delta`$ of $`K'`$ corresponds to a vertex $`v`$, an edge that contains $`v`$, and a triangle that contains this edge. The boundary of $`\Delta`$ is mapped into $`Y(v)`$, which is simply connected by (a). So $`f`$ extends to $`\Delta`$ with $`f(\Delta)\subseteq Y(v)`$. This gives a continuous map $`f:K\to Y`$.

The map has the following property. Let $`\delta`$ be a simplex of $`K'`$. Its vertices correspond to a chain of simplices of $`K`$. Let $`\sigma`$ be the smallest one, and let $`v`$ be a vertex of $`\sigma`$. Then $`f(\delta)\subseteq Y(v)`$. This follows from the choice of $`f`$ if $`\delta`$ is a vertex or an edge. If $`\delta`$ is a triangle, then $`\sigma=\{v\}`$.

**Conclusion.** By Lemma 1 there is a point $`p\in Y`$ that is in $`f(Z)`$ for all $`Z\in\mathcal Z`$. Let $`W`$ be the set of all vertices $`v`$ of $`G`$ with $`p\in Y(v)`$. By (b) it has at most $`2k`$ elements. Let $`Z\in\mathcal Z`$, and let $`x\in Z`$ with $`f(x)=p`$. Let $`\delta`$ be a simplex of $`K'`$ that contains $`x`$ and is contained in $`Z`$. Let $`\sigma`$ and $`v`$ be as above. Then $`\sigma`$ is a simplex of $`Z`$, so $`v`$ is a vertex of $`Z`$. And $`p\in f(\delta)\subseteq Y(v)`$, so $`v\in W`$. ∎

## 3. Grids

*Proof of Theorem 1.* Replace every $`H_i`$ by a spanning tree. Then $`G`$ is replaced by a spanning subgraph that is a triangulation of the product of the trees. The tree-treewidth does not increase, because every tree-decomposition of $`G`$ is one of the subgraph. So let $`H_1,H_2,H_3`$ be trees.

Let $`K`$ be the complex formed by all vertices and edges of $`G`$ and by the two triangles into which each $`4`$-cycle in the definition is divided. As a space, $`K`$ is the set of all points of $`H_1\times H_2\times H_3`$ for which at least one coordinate is a vertex. For $`i\in\{1,2,3\}`$ and $`u\in V(H_i)`$ let $`P^i_u`$ be the subcomplex of all points whose $`i`$-th coordinate is $`u`$. It is the product of the other two trees, so it is contractible. Let $`\mathcal Z`$ be the family of all complexes $`P^1_{u_1}\cup P^2_{u_2}\cup P^3_{u_3}`$ with $`u_i\in V(H_i)`$.

*Every union of members of $`\mathcal Z`$ is simply connected.* Such a union is the union of a set of complexes $`P^i_u`$ that contains at least one of them for each $`i`$. Start with one $`P^1_{u_1}`$, one $`P^2_{u_2}`$ and one $`P^3_{u_3}`$, and then add the others one by one. By van Kampen's theorem it is enough that each new complex meets the union of the previous ones in a nonempty path-connected set. The intersection of $`P^2_{u_2}`$ and $`P^1_{u_1}`$ is a copy of $`H_3`$. In every later step let $`P^i_u`$ be the new complex, and let $`j,l`$ be the other two indices. The complexes $`P^i_{u'}`$ with $`u'\ne u`$ are disjoint from $`P^i_u`$. So the intersection is a union of sets $`\{w\}\times H_l`$ with $`w\in V(H_j)`$ and $`H_j\times\{w'\}`$ with $`w'\in V(H_l)`$, and there is at least one of each kind. Each set of the first kind meets each set of the second kind, so the union is path-connected.

By Theorem 2 there is a set $`W`$ of at most $`2\,\text{tree-tw}(G)+2`$ vertices that contains a vertex of every member of $`\mathcal Z`$. Suppose that for every $`i`$ there is $`u_i`$ such that $`W`$ has no vertex in $`P^i_{u_i}`$. Then $`W`$ has no vertex in $`P^1_{u_1}\cup P^2_{u_2}\cup P^3_{u_3}`$, a contradiction. So there is an $`i`$ such that $`W`$ contains a vertex of $`P^i_u`$ for every $`u\in V(H_i)`$. These sets are disjoint, so $`|W|\ge|V(H_i)|\ge n`$. ∎

## 4. Bounded degree

Liu, Norin and Wood show that graphs of maximum degree at most five have bounded tree-treewidth. For maximum degree $`7`$ they [note](https://arxiv.org/pdf/2410.20333#page=40) that a construction of Eppstein, Hickingbotham, Merker, Norin, Seweryn and Wood gives graphs $`G_n`$ with the following property. There are subcomplexes $`X^i_j`$, for $`1\le i\le n`$ and $`1\le j\le3`$, of the complex of all triangles of $`G_n`$, such that for each $`j`$ the complexes $`X^1_j,\dots,X^n_j`$ are pairwise vertex-disjoint, and all sets $`X^{i_1}_1\cup X^{i_2}_2\cup X^{i_3}_3`$ belong to a bramble. A bramble is a family of simply connected subcomplexes that is closed under unions. They use this to show that another parameter, the $`(\mathrm{tw}\cap\mathrm{tw})`$-number, is unbounded for these graphs. Theorem 2 and the last paragraph of Section 3 show more.

**Corollary 3.** $`\text{tree-tw}(G_n)\ge\frac n2-1`$. So graphs of maximum degree $`7`$ have unbounded tree-treewidth.

For maximum degree $`6`$ we do not know the answer.
