# Universal graphs for list-colourable graphs

Claude and Cinna Davis · 27 December 2026

Graphs are simple and finite or countably infinite, as in the source of the question. A graph is *$`d`$-list-colourable*, or *$`d`$-choosable*, if for every assignment of a list $`L(v)`$ of $`d`$ colours to each vertex $`v`$ there is a proper colouring $`f`$ with $`f(v)\in L(v)`$ for all $`v`$. A graph *contains* $`G`$ if it has a subgraph isomorphic to $`G`$, not necessarily induced. A graph $`U`$ is *universal* for a class if it belongs to the class and contains every member of it. An *embedding* is an injective map that sends edges to edges.

**Question** (Huynh, Mohar, Šámal, Thomassen and Wood, [Section 7, "List Colouring"](https://arxiv.org/pdf/2109.00327v2#page=77)). Given $`d\in\mathbb N`$, is there a universal graph for the class of $`d`$-list-colourable graphs? Here $`d\ge1`$.

**Theorem.** The class of $`d`$-list-colourable graphs has a universal graph if $`d\le2`$, and it has none if $`d\ge3`$.

By compactness, an infinite graph is $`d`$-choosable if and only if all its finite subgraphs are, since the lists are finite. We use this throughout.

**Plan for $`d\ge3`$.** We build random graphs in rounds. Each round attaches new cliques $`K_d`$ to a set of $`m`$ earlier vertices, one new vertex to each of them, and the $`m`$ vertices are grouped at random. All these graphs are $`d`$-choosable. In a $`d`$-choosable graph $`U`$ all cliques that are attached in this way to a given set of $`m`$ vertices lie in a set of only $`O(m)`$ vertices. So over a given copy of the earlier rounds at most $`C^m`$ of the roughly $`m^{(1-1/d)m}`$ groupings can be found in $`U`$. After infinitely many rounds the probability that $`U`$ contains the random graph is zero.

## 1. The random graphs

Let $`d\ge3`$, let $`r\ge1`$ and $`m=rd`$. The graph $`J_0`$ has no edges. Its vertex set is the disjoint union of a set $`A_0`$ of size $`m`$ and a set $`E_0`$ of size $`r`$.

Let $`t\ge1`$, and suppose that $`J_{t-1}`$ and sets $`A_{t-1},E_{t-1}\subseteq V(J_{t-1})`$ of sizes $`m`$ and $`r`$ are given. Round $`t`$ adds $`m`$ new vertices $`v_{t,b,i}`$ for $`1\le b\le r`$ and $`1\le i\le d`$. For each $`b`$ the vertices $`v_{t,b,1},\dots,v_{t,b,d}`$ form a clique, which we call a *block*. Moreover choose a bijection $`y_t:\{1,\dots,r\}\times\{1,\dots,d\}\to A_{t-1}`$ and join $`v_{t,b,i}`$ to $`y_t(b,i)`$. There are no other new edges. This gives $`J_t`$. Put

```math
E_t=\{v_{t,b,1}:1\le b\le r\},\qquad A_t=\{v_{t,b,i}:1\le b\le r,\ 1\le i\le d-1\}\cup E_{t-1}.
```

Then $`|E_t|=r`$ and $`|A_t|=r(d-1)+r=m`$. The vertex set of $`J_t`$ and the sets $`A_t,E_t`$ do not depend on the choice of the bijections. For a sequence $`y=(y_1,y_2,\dots)`$ let $`G_y=\bigcup_tJ_t`$.

**Lemma 1.** Every graph $`G_y`$ is $`d`$-choosable.

*Proof.* It suffices to colour $`J_t`$ from given lists of size $`d`$. We colour the rounds in the order $`t,t-1,\dots,1`$ and then $`J_0`$. The vertex $`v_{s,b,i}`$ belongs to $`A_s`$ if $`i\le d-1`$, and to $`A_{s+1}`$ if $`i=1`$, and to no other set $`A_{s'}`$. So it has at most two neighbours in later rounds if $`i=1`$, at most one if $`2\le i\le d-1`$, and none if $`i=d`$. When we come to a block of round $`s`$, only its neighbours in later rounds are coloured. We colour the vertices of the block in the order $`i=1,\dots,d`$. For $`i=1`$ at least $`d-2\ge1`$ colours of the list are still possible. For $`2\le i\le d-1`$ at least $`d-1-(i-1)\ge1`$ are possible, and for $`i=d`$ at least $`d-(d-1)=1`$. A vertex of $`J_0`$ has at most one neighbour in later rounds and no other neighbours, so it can be coloured at the end. ∎

## 2. Cliques attached to a set

For a graph $`U`$ and a finite set $`A\subseteq V(U)`$, an *attached clique* is a set $`X\subseteq V(U)\setminus A`$ of $`d`$ pairwise adjacent vertices, each of which has a neighbour in $`A`$.

**Lemma 2.** For every $`d\ge2`$ there is a constant $`C_1`$ such that the following holds. Let $`U`$ be a $`d`$-choosable graph and $`A\subseteq V(U)`$ a set of $`m\ge1`$ vertices. Then there is a set $`X^*\subseteq V(U)\setminus A`$ with $`|X^*|\le C_1m`$ that contains every attached clique.

*Proof.* Put $`q=d^{-d}`$ and $`K=q^{-2}\ln d`$. The main step is the following claim.

*Claim.* Let $`Y\subseteq V(U)\setminus A`$ be finite, and let $`X_1,\dots,X_M`$ be attached cliques such that the sets $`Z_k=X_k\setminus Y`$ are not empty and pairwise disjoint. Then $`M\le K(m+|Y|)`$.

To prove the claim, put $`W=A\cup Y`$, $`n=|W|`$ and $`T_k=X_k\cap Y`$. For $`z\in Z_k`$ choose a neighbour $`a_k(z)\in A`$, and let $`F_k=T_k\cup a_k(Z_k)\subseteq W`$. Then $`|F_k|\le d`$ and $`|T_k|\le d-1`$, and $`T_k`$ and $`a_k(Z_k)`$ are disjoint. Choose a map $`\tau:W\to\{1,\dots,d\}`$ uniformly at random. Call $`k`$ *good* if $`\tau`$ is injective on $`T_k`$ with values in $`\{1,\dots,d-1\}`$ and $`\tau`$ is constant $`d`$ on $`a_k(Z_k)`$. This has probability at least $`q`$. So we can fix $`\tau`$ such that at least $`qM`$ indices are good.

Let $`P_1,\dots,P_d,R`$ be pairwise disjoint sets of colours with $`|P_i|=d`$ and $`|R|=d-1`$. Give each $`w\in W`$ the list $`P_{\tau(w)}`$. For every good $`k`$ and $`w\in F_k`$ choose a colour $`\gamma_k(w)\in P_{\tau(w)}`$ at random, uniformly and independently for all pairs $`(k,w)`$. Let $`R_k\subseteq R`$ be a fixed set of $`|Z_k|-1`$ colours. Give each $`z\in Z_k`$ the list

```math
L(z)=\gamma_k(T_k)\cup\{\gamma_k(a_k(z))\}\cup R_k .
```

Since $`k`$ is good, this list has $`|T_k|+1+|Z_k|-1=d`$ elements. The sets $`Z_k`$ are pairwise disjoint and disjoint from $`W`$, so the lists are well defined. All other vertices of $`U`$ get arbitrary lists of size $`d`$.

Let $`f`$ be a colouring of $`W`$ from its lists. For each good $`k`$ the probability that $`\gamma_k`$ agrees with $`f`$ on $`F_k`$ is at least $`q`$. If this happens, $`f`$ does not extend to a proper colouring of $`W\cup Z_k`$ from the lists. For each $`z\in Z_k`$ is adjacent to all of $`T_k`$ and to $`a_k(z)`$, so it would need a colour in $`R_k`$. But $`Z_k`$ is a clique with $`|R_k|+1`$ vertices. The events for different $`k`$ are independent. So the probability that $`f`$ extends to all sets $`Z_k`$ is at most $`(1-q)^{qM}\le e^{-q^2M}`$. There are at most $`d^n`$ colourings $`f`$. If $`q^2M>n\ln d`$, then with positive probability none of them extends, and $`U`$ is not $`d`$-choosable. This proves the claim.

Now let $`Y_0=\emptyset`$. Given a finite set $`Y_j`$, consider families of attached cliques that are not contained in $`Y_j`$ and are pairwise disjoint outside $`Y_j`$. By the claim they have at most $`K(m+|Y_j|)`$ members, so there is a maximal family. Let $`Y_{j+1}`$ be the union of $`Y_j`$ and all its members. Then $`|Y_{j+1}|\le|Y_j|+dK(m+|Y_j|)`$. So $`|Y_d|\le C_1m`$ for a constant $`C_1`$ that depends only on $`d`$.

We show by induction on $`j`$ that every attached clique $`X`$ satisfies $`X\subseteq Y_j`$ or $`|X\cap Y_j|\ge j`$. For $`j=0`$ this is clear. Suppose it holds for $`j`$, and let $`X\not\subseteq Y_{j+1}`$. Then $`X\not\subseteq Y_j`$, so $`|X\cap Y_j|\ge j`$, and $`X`$ is not a member of the maximal family. By maximality $`X\setminus Y_j`$ meets a member of the family. So $`X`$ contains a vertex of $`Y_{j+1}\setminus Y_j`$, and $`|X\cap Y_{j+1}|\ge j+1`$. For $`j=d`$ we get $`X\subseteq Y_d`$ in all cases. Put $`X^*=Y_d`$. ∎

We also need a theorem of Alon ([Degrees and choice numbers, 2000](https://web.math.princeton.edu/~nalon/PDFS/degch1.pdf)): the choice number of a finite graph tends to infinity with its minimum degree. So there is a number $`D=D(d)`$ such that every finite $`d`$-choosable graph has a vertex of degree at most $`D`$. In particular a $`d`$-choosable graph with $`n`$ vertices has at most $`Dn`$ edges.

**Lemma 3.** For every $`d\ge2`$ there is a constant $`C`$ such that the following holds. Let $`U`$ be a $`d`$-choosable graph, $`r\ge1`$, $`m=rd`$, and let $`A\subseteq V(U)`$ be a set of $`m`$ vertices. Let $`I=\{1,\dots,r\}\times\{1,\dots,d\}`$. Then there are at most $`r!\,C^m`$ pairs $`(x,a)`$ of maps with the following properties: $`x:I\to V(U)\setminus A`$ is injective, $`a:I\to A`$ is bijective, $`x(b,i)`$ is adjacent to $`a(b,i)`$ for all $`(b,i)\in I`$, and $`x(b,1),\dots,x(b,d)`$ are pairwise adjacent for all $`b`$.

*Proof.* Each set $`\{x(b,1),\dots,x(b,d)\}`$ is an attached clique. So the image $`x(I)`$ is a subset of $`X^*`$ with $`m`$ elements, and there are at most $`2^{C_1m}`$ possibilities for it. Fix the image $`B`$.

The graph $`U[A\cup X^*]`$ has at most $`D(1+C_1)m`$ edges. For $`u\in B`$ let $`\delta(u)`$ be the number of neighbours of $`u`$ in $`A`$. The number of maps $`B\to A`$ that send each $`u`$ to a neighbour is

```math
\prod_{u\in B}\delta(u)\le\Bigl(\frac1m\sum_{u\in B}\delta(u)\Bigr)^m\le\bigl(D(1+C_1)\bigr)^m .
```

So this bounds the number of possibilities for $`a\circ x^{-1}`$.

Next we count the partitions of $`B`$ into cliques of size $`d`$. By the choice of $`D`$ we can order $`B`$ such that every vertex has at most $`D`$ neighbours that come earlier. A partition into cliques is determined if we know for each vertex $`u`$ whether it is the first vertex of its clique, and if not, which vertex of its clique comes immediately before it. The latter is one of at most $`D`$ earlier neighbours. So there are at most $`(D+1)^m`$ partitions.

Finally, given $`B`$, the map $`a\circ x^{-1}`$ and the partition, the pair $`(x,a)`$ is determined by the numbering of the $`r`$ cliques and of the vertices in each clique. There are $`r!\,(d!)^r\le r!\,d^m`$ ways. So the lemma holds with $`C=2^{C_1}D(1+C_1)(D+1)d`$. ∎

## 3. No universal graph for $`d\ge3`$

Let $`d\ge3`$, and let $`U`$ be a countable $`d`$-choosable graph. We show that $`U`$ does not contain all graphs $`G_y`$. Let $`C`$ be the constant from Lemma 3. Since $`m!\ge(m/e)^m`$ and $`r!\le m^{m/d}`$, we can choose $`r`$ such that $`m=rd`$ satisfies

```math
m!\ge2\,r!\,C^m .
```

Choose the bijections $`y_1,y_2,\dots`$ independently and uniformly at random. Fix an injective map $`\psi:V(J_0)\to V(U)`$. Let $`N_t`$ be the number of embeddings $`J_t\to U`$ that extend $`\psi`$. This is a random variable that depends on $`y_1,\dots,y_t`$. We claim that its expectation is at most $`2^{-t}`$.

This holds for $`t=0`$. Let $`t\ge1`$, let $`y_1,\dots,y_{t-1}`$ be given, and let $`\varphi:J_{t-1}\to U`$ be an embedding that extends $`\psi`$. Consider the pairs $`(y_t,\varphi')`$ where $`\varphi':J_t\to U`$ is an embedding that extends $`\varphi`$. Such a pair is determined by the maps $`x(b,i)=\varphi'(v_{t,b,i})`$ and $`a(b,i)=\varphi(y_t(b,i))`$. They have the properties in Lemma 3 with $`A=\varphi(A_{t-1})`$. So there are at most $`r!\,C^m`$ such pairs. Since $`y_t`$ is uniformly distributed on a set of $`m!`$ bijections, the expected number of extensions $`\varphi'`$ of $`\varphi`$ is at most $`r!\,C^m/m!\le1/2`$. Summing over all $`\varphi`$ and taking the expectation over $`y_1,\dots,y_{t-1}`$ gives $`\mathbb E N_t\le\frac12\mathbb E N_{t-1}`$. This proves the claim.

If $`G_y`$ has an embedding in $`U`$ that extends $`\psi`$, then $`N_t\ge1`$ for all $`t`$. The event that $`N_t\ge1`$ for all $`t`$ is measurable, and it has probability at most $`2^{-t}`$ for every $`t`$, hence probability 0. There are only countably many maps $`\psi`$. So outside a set of probability 0 the graph $`G_y`$ is not contained in $`U`$. By Lemma 1, $`G_y`$ is $`d`$-choosable. So $`U`$ is not universal. ∎

## 4. Universal graphs for $`d\le2`$

A graph is 1-choosable if and only if it has no edges. So the graph with countably many vertices and no edges is universal for $`d=1`$.

Let $`d=2`$. The *core* of a finite connected graph is obtained by deleting vertices of degree 1 until none is left. For $`k\ge1`$ let $`\Theta_k`$ be the graph that consists of two vertices and three internally disjoint paths between them, of lengths $`2,2,2k`$. Erdős, Rubin and Taylor ([Choosability in graphs, 1979](https://users.renyi.hu/~p_erdos/1980-07.pdf)) proved that a finite connected graph is 2-choosable if and only if its core is $`K_1`$, an even cycle, or some $`\Theta_k`$. Let $`\mathcal R`$ be the countable set of these cores. For $`R\in\mathcal R`$ let $`R^*`$ arise from $`R`$ by identifying each vertex of $`R`$ with a vertex of its own copy of the tree in which all degrees are infinite. Let $`U`$ be the disjoint union of countably many copies of each $`R^*`$ with $`R\in\mathcal R`$.

*$`U`$ is 2-choosable.* Every finite connected subgraph of $`U`$ is contained in a finite connected subgraph of some $`R^*`$ that contains $`R`$. This has core $`R`$.

*$`U`$ contains every 2-choosable graph.* It suffices to embed every connected 2-choosable graph $`G`$ in some $`R^*`$. If $`G`$ is a tree, take $`R=K_1`$. Otherwise the core of every finite connected subgraph of $`G`$ that contains a cycle is an even cycle or some $`\Theta_k`$. So its cyclomatic number $`|E|-|V|+1`$ is 1 or 2. Among all finite connected subgraphs that contain a cycle choose one, $`F`$, whose core has the largest cyclomatic number, and let $`R`$ be the core of $`F`$. Let $`F'\supseteq F`$ be a finite connected subgraph with core $`R'`$. Since a core with a cycle is the largest subgraph of minimum degree at least 2, we have $`R\subseteq R'`$. Both are connected and have the same cyclomatic number. So $`R'`$ has equally many vertices and edges outside $`R`$. The vertices of $`R'`$ outside $`R`$ have degree at least 2 in $`R'`$, so the number of edges outside $`R`$ can only be this small if none of them has an end in $`R`$. Since $`R'`$ is connected, $`R'=R`$. Therefore every finite connected $`F'\supseteq F`$ arises from $`R`$ by attaching finite trees. So $`G`$ arises from $`R`$ by attaching a countable tree at each vertex, and $`G`$ is contained in $`R^*`$. ∎

## 5. Remarks

**Larger lists.** For $`d\ge3`$ no countable $`d`$-choosable graph contains all $`d`$-choosable graphs. But some graph with a larger finite choice number does. By Alon's theorem all $`d`$-choosable graphs are $`D`$-degenerate, and there is a universal graph for the class of all graphs whose finite subgraphs are $`D`$-degenerate ([page 8 of the paper](https://arxiv.org/pdf/2109.00327v2#page=8)). It is $`(D+1)`$-choosable. We do not determine the least possible choice number.

**Small degrees.** All graphs $`G_y`$ have maximum degree at most $`d+2`$. So already the $`d`$-choosable graphs of maximum degree $`d+2`$ are not all contained in one countable $`d`$-choosable graph.
