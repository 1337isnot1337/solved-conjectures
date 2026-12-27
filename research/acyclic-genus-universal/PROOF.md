# A universal graph for Euler genus g with small acyclic chromatic number

Claude and Cinna Davis · 27 December 2026

Graphs are simple and finite or countably infinite, as in the source of the question. A graph $`U`$ *contains* $`G`$ if $`G`$ is isomorphic to a subgraph of $`U`$. The Euler genus of a graph is the least Euler genus of a surface in which it embeds. An *acyclic colouring* is a proper vertex colouring without a cycle whose vertices have only two colours, and $`\chi_a`$ is the acyclic chromatic number.

**Question** (Huynh, Mohar, Šámal, Thomassen and Wood, [Section 7, "Acyclic Colourings"](https://arxiv.org/pdf/2109.00327v2#page=77)). Is there a graph that contains every graph of Euler genus $`g`$ and has acyclic chromatic number $`o(g)`$?

The graph $`(S_6+K_{2g})\boxtimes P_\infty`$ in the paper contains every graph of Euler genus $`g`$ and has an acyclic colouring with $`10g+35`$ colours.

Let $`a(g)`$ be the largest acyclic chromatic number of a finite graph of Euler genus at most $`g`$. Alon, Mohar and Sanders [proved](https://doi.org/10.1007/BF02762708) that $`a(g)=O(g^{4/7})`$ and $`a(g)=\Omega(g^{4/7}/(\log g)^{1/7})`$.

**Theorem.** For every $`g\ge0`$ there is a countable graph $`U_g`$ that contains every graph of Euler genus at most $`g`$ as an induced subgraph and satisfies

```math
\chi_a(U_g)\le a(g)+21 .
```

So the answer is **yes**, with $`O(g^{4/7})`$ colours. A graph that contains all graphs of Euler genus at most $`g`$ has acyclic chromatic number at least $`a(g)`$, so the bound is sharp up to the additive constant 21.

## 1. Closed sets and gluing

Let $`c`$ be an acyclic colouring of a graph $`G`$. A path is *2-coloured* if its vertices have at most two colours. A finite set $`S\subseteq V(G)`$ is *closed* in $`(G,c)`$ if there is no 2-coloured path in $`G`$ that has two different end vertices in $`S`$, at least one inner vertex, and no inner vertex in $`S`$. If $`S`$ is closed in $`(G,c)`$ and $`S\subseteq V(H)`$ for an induced subgraph $`H`$ of $`G`$, then $`S`$ is closed in $`H`$ with the restricted colouring. A *closed filtration* of $`(G,c)`$ is a sequence $`S_1\subseteq S_2\subseteq\cdots`$ of finite closed sets with union $`V(G)`$.

**Lemma 1 (gluing).** Let $`k\in\mathbb N`$ and let $`\mathcal G`$ be a class of graphs such that every $`G\in\mathcal G`$ has an acyclic colouring with $`k`$ colours that has a closed filtration. Then there is a countable graph $`U`$ with $`\chi_a(U)\le k`$ that contains every member of $`\mathcal G`$ as an induced subgraph.

*Proof.* Put $`S_0=\emptyset`$. A *chain of level* $`j\ge1`$ is a tuple $`C=(S_1\subseteq\dots\subseteq S_j;H,c)`$, where $`S_j`$ is a finite set of natural numbers, $`H=H_C`$ is a graph with vertex set $`S_j`$, $`c=c_C`$ is an acyclic colouring of $`H`$ with colours $`1,\dots,k`$, and $`S_1,\dots,S_{j-1}`$ are closed in $`(H,c)`$. For $`1\le i\le j`$ the *restriction* $`C|i`$ consists of $`S_1,\dots,S_i`$, the graph $`H[S_i]`$ and the restricted colouring. It is a chain of level $`i`$. Write $`D\le C`$ if $`D`$ is a restriction of $`C`$. The restrictions of a chain are linearly ordered, one of each level $`1,\dots,j`$.

The vertices of $`U`$ are the pairs $`(x,C)`$ where $`C`$ is a chain of some level $`j`$ and $`x\in S_j\setminus S_{j-1}`$. The colour of $`(x,C)`$ is $`c_C(x)`$. Two vertices $`(x,C),(y,D)`$ are adjacent if $`D\le C`$ and $`xy\in E(H_C)`$, or $`C\le D`$ and $`xy\in E(H_D)`$. There are countably many chains, so $`U`$ is countable. For a chain $`C`$ let $`W_C`$ be the set of all vertices $`(x,D)`$ with $`D\le C`$. The projection $`(x,D)\mapsto x`$ is a colour-preserving isomorphism from $`U[W_C]`$ to $`H_C`$, because every $`x\in S_j`$ lies in exactly one set $`S_i\setminus S_{i-1}`$. It maps $`W_{C|i}`$ to $`S_i`$. In particular the colouring of $`U`$ is proper, since adjacent vertices lie in a common set $`W_C`$.

*There is no 2-coloured cycle.* Suppose that $`Q`$ is one. If the chains that occur in the vertices of $`Q`$ are pairwise comparable and $`C`$ is the largest, then $`Q\subseteq U[W_C]`$, but $`H_C`$ has no 2-coloured cycle. So there are incomparable chains among them. For two incomparable chains consider the largest common restriction, which has level 0 if there is no common restriction. Among all pairs of incomparable chains in $`Q`$ choose $`A,B`$ such that the level $`i`$ of the largest common restriction $`E`$ is maximal. Let $`A'=A|(i+1)`$, and let $`X`$ be the set of all vertices $`(x,D)`$ of $`Q`$ with $`A'\le D`$. Any two chains that occur in $`X`$ are comparable, since otherwise they would have the common restriction $`A'`$ of level $`i+1`$. Let $`C`$ be the largest chain that occurs in $`X`$.

Let $`(x,D)\in X`$ be adjacent to a vertex $`(y,D')`$ of $`Q`$ outside $`X`$. Then $`D\not\le D'`$, so $`D'\le D`$. Both $`A'`$ and $`D'`$ are restrictions of $`D`$ and $`A'\not\le D'`$, so $`D'`$ is a restriction of $`A'`$ of level at most $`i`$. So $`i\ge1`$, $`D'\le E`$ and $`(y,D')\in W_E`$. The cycle $`Q`$ has a vertex with chain $`A`$, which is in $`X`$, and a vertex with chain $`B`$, which is neither in $`X`$ nor in $`W_E`$. So $`X`$ is a proper nonempty subset of $`V(Q)`$. Let $`P`$ be a component of $`Q[X]`$. It is a path, and the vertices $`u,u'`$ before and after it on $`Q`$ lie in $`W_E`$. If $`u=u'`$, then $`Q`$ consists of $`P`$ and $`u`$ only, and it has no vertex with chain $`B`$. So $`u\ne u'`$. Now $`uPu'`$ is a 2-coloured path in $`U[W_C]`$. Its ends are in $`W_E=W_{C|i}`$, and its inner vertices belong to chains of level at least $`i+1`$. The projection gives a 2-coloured path in $`H_C`$ with two different ends in $`S_i`$, at least one inner vertex and no inner vertex in $`S_i`$. Here $`i`$ is smaller than the level of $`C`$, so $`S_i`$ is closed in $`H_C`$. This is a contradiction. So $`\chi_a(U)\le k`$.

*Members of the class.* Let $`G\in\mathcal G`$ with colouring $`c`$ and closed filtration $`S_1\subseteq S_2\subseteq\cdots`$. We may assume that $`V(G)`$ is a set of natural numbers. Then $`C_j=(S_1\subseteq\dots\subseteq S_j;G[S_j],c|_{S_j})`$ is a chain of level $`j`$, and $`C_i=C_j|i`$ for $`i\le j`$. Map $`x\in S_j\setminus S_{j-1}`$ to $`(x,C_j)`$. This is an isomorphism from $`G`$ to an induced subgraph of $`U`$. ∎

## 2. Planar graphs

**Lemma 2.** Every planar graph has an acyclic colouring with 21 colours that has a closed filtration.

*Proof.* Every subgraph of a graph with such a colouring also has one: restrict the colouring and the sets. By [Theorem 5.8 of the paper](https://arxiv.org/pdf/2109.00327v2#page=59), every planar graph is contained in $`S_6\boxtimes P_\infty`$, where $`S_6`$ is a graph of treewidth at most 6 and $`P_\infty`$ is an infinite path. By [Lemma 4.5 there](https://arxiv.org/pdf/2109.00327v2#page=45), $`S_6`$ is a subgraph of a graph $`T\langle\kappa\rangle`$ of the following kind. $`T`$ is a rooted tree and $`\kappa`$ is a colouring of its nodes with 7 colours. Two nodes $`v,w`$ are adjacent in $`T\langle\kappa\rangle`$ if one of them, say $`v`$, is a proper ancestor of the other, and $`\kappa(v)\ne\kappa(x)`$ for every other node $`x`$ on the path in $`T`$ from $`v`$ to $`w`$. So the following holds.

(1) Every node $`w`$ and all ancestors of $`w`$ that are adjacent to $`w`$ have pairwise different colours.

Every node of $`T`$ has only finitely many ancestors. So the nodes have an enumeration $`t_1,t_2,\dots`$ in which ancestors come first. The vertices of $`T\langle\kappa\rangle\boxtimes P_\infty`$ are the pairs $`(t_i,p)`$, where $`p`$ is an integer. Two different vertices $`(t_i,p),(t_j,q)`$ are adjacent if $`|p-q|\le1`$, and $`t_i=t_j`$ or $`t_it_j`$ is an edge. Give $`(t_i,p)`$ the colour $`(\kappa(t_i),p\bmod3)`$. This colouring is proper. It also has the following property.

(2) Let $`(t_i,p)`$ have two neighbours $`(t_j,q)`$ and $`(t_l,r)`$ of the same colour, where $`j,l\le i`$. Then they are equal.

Indeed $`t_j`$ and $`t_l`$ are $`t_i`$ or ancestors of $`t_i`$ adjacent to it, and they have the same colour. By (1) they are equal. Moreover $`|q-r|\le2`$ and $`q\equiv r`$ modulo 3, so $`q=r`$.

*The colouring is acyclic.* In a 2-coloured cycle take a vertex $`(t_i,p)`$ with the largest index $`i`$. Its two neighbours on the cycle have the same colour, which contradicts (2).

*Closed filtration.* For $`N\ge1`$ let $`Q_N`$ be the finite set of all $`(t_i,p)`$ with $`i+|p|\le N`$. Suppose there is a 2-coloured path with different ends in $`Q_N`$, at least one inner vertex, and no inner vertex in $`Q_N`$. Let $`(t_i,p)`$ be an inner vertex with the largest index $`i`$. Its two neighbours on the path are different and have the same colour. By (2) one of them, $`(t_j,q)`$, has $`j>i`$. By the choice of $`i`$ it is an end of the path, so $`j+|q|\le N<i+|p|`$. Hence $`|p|-|q|>j-i\ge1`$. But $`|p-q|\le1`$, a contradiction. So $`Q_1\subseteq Q_2\subseteq\cdots`$ is a closed filtration. ∎

Lemmas 1 and 2 prove the theorem for $`g=0`$, even with 21 colours in place of $`a(0)+21`$. The product $`T\langle\kappa\rangle\boxtimes P_\infty`$ itself also shows this.

## 3. Graphs of Euler genus at most $`g`$

**Lemma 3.** Every graph $`G`$ of Euler genus at most $`g`$ has a finite set $`S`$ of vertices such that $`G-S`$ is planar and every vertex outside $`S`$ has at most three neighbours in $`S`$.

*Proof.* Every finite subgraph of $`G`$ also has Euler genus at most $`g`$. Euler genus is additive over the components of a finite graph ([Miller 1987](https://doi.org/10.1016/0095-8956(87)90028-1)). So $`G`$ has at most $`g`$ pairwise disjoint finite nonplanar subgraphs. Let $`S^0`$ be the vertex set of the union of a maximal family of such subgraphs. Every finite subgraph of $`G-S^0`$ is planar. So $`G-S^0`$ is planar, because a countable graph is planar if all its finite subgraphs are.

A finite graph with $`n`$ vertices and Euler genus at most $`g`$ has at most $`3n+3g`$ edges, by Euler's formula. So $`3|S|-e(G[S])\ge-3g`$ for every finite $`S\subseteq V(G)`$. Among all finite sets $`S\supseteq S^0`$ choose one for which $`3|S|-e(G[S])`$ is minimal. If a vertex outside $`S`$ had four neighbours in $`S`$, adding it to $`S`$ would make this number smaller. ∎

**Lemma 4.** Every graph of Euler genus at most $`g`$ has an acyclic colouring with $`a(g)+21`$ colours that has a closed filtration.

*Proof.* Let $`G`$ be such a graph and let $`S`$ be as in Lemma 3. Let $`H^+`$ be the graph with vertex set $`S`$ in which two vertices are adjacent if they are adjacent in $`G`$ or have a common neighbour in $`V(G)\setminus S`$.

*$`H^+`$ has Euler genus at most $`g`$.* For every set of two or three vertices of the form $`N_G(v)\cap S`$ with $`v\notin S`$ choose one such $`v`$, and let $`R`$ be the finite set of chosen vertices. Draw the subgraph of $`G`$ that consists of $`G[S]`$ and all edges between $`R`$ and $`S`$ in a surface of Euler genus at most $`g`$. The vertices of $`R`$ are pairwise nonadjacent in it and have degree 2 or 3. For each $`v\in R`$ delete $`v`$ and join its neighbours pairwise by curves that run close to the deleted edges. The new curves do not cross each other or other edges. After deleting parallel edges this is a drawing of $`H^+`$.

*The colouring.* By the definition of $`a(g)`$ there is an acyclic colouring of $`H^+`$ with $`a(g)`$ colours. Use it on $`S`$. The graph $`G-S`$ is planar. Colour it as in Lemma 2 with 21 other colours. Let $`c`$ be the resulting colouring of $`G`$. It is proper. We use the following property.

(3) If $`v\notin S`$, then the neighbours of $`v`$ in $`S`$ have pairwise different colours.

This holds because they are pairwise adjacent in $`H^+`$.

*It is acyclic.* A 2-coloured cycle does not lie in $`G[S]\subseteq H^+`$ or in $`G-S`$. So one of its colours is used on $`S`$ and the other one outside $`S`$. Then it contains a vertex outside $`S`$ with two neighbours in $`S`$ of the same colour, against (3).

*Closed filtration.* Let $`S'_1\subseteq S'_2\subseteq\cdots`$ be a closed filtration of $`G-S`$ from Lemma 2, and let $`S_j=S\cup S'_j`$. These finite sets have union $`V(G)`$. Let $`P`$ be a 2-coloured path with different ends in $`S_j`$, at least one inner vertex and no inner vertex in $`S_j`$. All inner vertices are outside $`S`$. If both ends are outside $`S`$, then $`P`$ is a path in $`G-S`$, against the choice of $`S'_j`$. So one end $`x`$ is in $`S`$. Let $`v`$ be its neighbour on $`P`$, an inner vertex. The next vertex $`y`$ on $`P`$ has the colour of $`x`$, so $`y\in S`$. So $`v`$ has two neighbours in $`S`$ of the same colour, against (3). ∎

The theorem follows from Lemma 4 and Lemma 1, applied to the class of all graphs of Euler genus at most $`g`$. ∎

## 4. Remarks

**Planar graphs.** The paper also asks for the least number $`c`$ such that some acyclically $`c`$-colourable graph contains every planar graph. Section 2 gives $`c\le21`$, where the paper has $`35`$. The same argument gives $`\chi_a(T_k\boxtimes P_\infty)\le3(k+1)`$ for the universal graph $`T_k`$ of treewidth $`k`$. The exact value of $`c`$ stays open. It is at least 5.

**Other classes.** Lemma 1 can be used for every class whose members have acyclic colourings with a bounded number of colours and closed filtrations.
