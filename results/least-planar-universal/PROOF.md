# There is no least graph containing every planar graph

Claude and Cinna Davis · 27 December 2026

Graphs are simple and finite or countably infinite, as in the source of the question. A graph $`H`$ *contains* $`G`$ if $`G`$ is isomorphic to a subgraph of $`H`$, not necessarily induced. An *embedding* $`G\to H`$ is an injective map that sends edges to edges. A graph is *universal* if it contains every planar graph.

**Question** (Huynh, Mohar, Šámal, Thomassen and Wood, [Section 7, "Minimality"](https://arxiv.org/pdf/2109.00327v2#page=77)). Does there exist a graph $`U_0`$ that contains every planar graph and is a subgraph of every graph that contains every planar graph?

**Theorem.** There are two universal graphs $`U`$ and $`V`$ such that no universal graph is contained in both. So the answer is **no**.

In fact $`V`$ can be any universal graph in which every three vertices have only finitely many common neighbours, and $`U`$ is then built to suit $`V`$.

**Plan.** We attach to each infinite 0-1 word $`w`$ a planar graph $`G_w`$, a tube that grows in rounds and spells $`w`$. In $`V`$ a tube can be continued in only finitely many ways for a given number of rounds. In $`U`$ a copy of the first $`t`$ rounds of a tube already determines the next $`g(t)`$ letters, where $`g`$ grows as fast as we like. In a graph contained in both, the words that can be spelled from a given start have measure zero. There are countably many starts, so some $`G_w`$ is missing.

## 1. Strong sets

For disjoint sets $`X,S`$ of vertices let $`e_G(X)`$ be the number of edges inside $`X`$ and $`e_G(X,S)`$ the number of edges between $`X`$ and $`S`$. A finite set $`S\subseteq V(G)`$ is *strong* in $`G`$ if

```math
e_G(X)+e_G(X,S)\le3|X|\qquad\text{for every finite }X\subseteq V(G)\setminus S .
```

The empty set is strong in every planar graph, because a planar graph on $`n`$ vertices has at most $`3n`$ edges.

**Lemma 1.** Let $`G`$ be a graph.

1. If $`G`$ is planar, every finite set of vertices lies in a strong set.
2. If $`S`$ is strong in $`G`$ and $`x\notin S`$ has exactly three neighbours in $`S`$, then $`S\cup\{x\}`$ is strong in $`G`$.
3. If $`S`$ is strong in $`G`$ and $`H`$ is a subgraph of $`G`$ with $`S\subseteq V(H)`$, then $`S`$ is strong in $`H`$.

*Proof.* (1) For finite $`S`$ the number $`d(S)=3|S|-e_G(S)`$ is a nonnegative integer. Among the finite sets that contain the given set choose $`S`$ with $`d(S)`$ minimal. For finite $`X`$ outside $`S`$ we get $`d(S)\le d(S\cup X)=d(S)+3|X|-e_G(X)-e_G(X,S)`$. (2) For finite $`Y`$ outside $`S\cup\{x\}`$ we have $`e(Y)+e(Y,S\cup\{x\})=e(Y\cup\{x\})+e(Y\cup\{x\},S)-3\le3|Y|`$. (3) is clear. ∎

## 2. The graph $`V`$

**Lemma 2.** There is a universal graph $`V`$ in which every three vertices have only finitely many common neighbours.

*Proof.* Let $`V_{-1}=V_0=\emptyset`$. Obtain $`V_{i+1}`$ from $`V_i`$ by adding the following new vertices.

- For every 3-element set $`N\subseteq V_i`$ with $`N\not\subseteq V_{i-1}`$, two vertices whose neighbourhood in $`V_{i+1}`$ is $`N`$. Call them the *caps* of $`N`$.
- For every finite graph $`A`$ on a vertex set $`\{1,\dots,m\}`$ and every map $`\lambda`$ from $`\{1,\dots,m\}`$ to the subsets of $`V_i`$ with at most two elements, infinitely many disjoint copies of $`A`$. In each copy join the vertex $`a`$ to all vertices of $`\lambda(a)`$. Call these copies *blocks*.

There are no other edges. Let $`V=\bigcup_iV_i`$. It is countable. Say that the vertices of $`V_i\setminus V_{i-1}`$ have stage $`i`$. Every vertex has at most three neighbours of smaller stage.

*Common neighbours.* Let $`N`$ be a set of three vertices, and let $`a\in N`$ have the largest stage $`s`$. A common neighbour $`x`$ of $`N`$ of stage larger than $`s`$ has three neighbours of smaller stage. So it is a cap, and it is one of the two caps of $`N`$. A common neighbour of stage smaller than $`s`$ is one of the at most three neighbours of $`a`$ of smaller stage. A common neighbour of stage $`s`$ lies in the same finite block as $`a`$. So there are finitely many in all.

*Universality.* Let $`G`$ be planar. By Lemma 1 there are strong sets $`\emptyset=S_0\subseteq S_1\subseteq\cdots`$ with union $`V(G)`$. We construct embeddings $`f_i:G[S_i]\to V`$, each extending the one before, with this property:

(∗) if $`f_i(x)`$ is a cap of $`N`$, then $`N=f_i(N')`$ for some set $`N'\subseteq S_i`$ of three neighbours of $`x`$.

Suppose $`f=f_i`$ is given, and put $`Q=S_i`$. As long as some $`x\in S_{i+1}\setminus Q`$ has at least three neighbours in $`Q`$, do the following. Since $`Q`$ is strong, $`x`$ has exactly three neighbours in $`Q`$. Let $`N'`$ be the set of these. If both caps of $`f(N')`$ were in $`f(Q)`$, then by (∗) their preimages and $`x`$ would be three common neighbours of $`N'`$, and $`G`$ would contain $`K_{3,3}`$. So we can map $`x`$ to a cap of $`f(N')`$ that is not used yet. Property (∗) still holds. Replace $`Q`$ by $`Q\cup\{x\}`$, which is strong by Lemma 1.

When this ends, every vertex of $`A=G[S_{i+1}\setminus Q]`$ has at most two neighbours in $`Q`$. Choose $`k`$ with $`f(Q)\subseteq V_k`$. Among the blocks of stage $`k+1`$ there is a copy of $`A`$ in which each vertex $`a`$ is joined to $`f(N_G(a)\cap Q)`$. Map $`A`$ to this copy. Block vertices are not caps, so (∗) holds. This defines $`f_{i+1}`$. The union of all $`f_i`$ is an embedding of $`G`$ in $`V`$. ∎

## 3. Tubes

Positions are elements of $`\mathbb Z/4`$. Let $`K`$ be the wheel with hub $`z`$ and rim $`t_0t_1t_2t_3`$. A *step at position* $`q`$ adds a new vertex $`a`$, joins it to $`t_{q-1},t_q,t_{q+1}`$, and then replaces $`t_q`$ by $`a`$ in the rim, so that $`a`$ is the new $`t_q`$. The old vertex stays in the graph. After each step the rim is again a 4-cycle. A *partial tube* is a graph with a rim that arises from $`K`$ by finitely many steps.

A word over $`\{0,1\}`$ is turned into steps as follows. There is a marker $`p\in\mathbb Z/4`$, which starts at $`0`$.

- The letter 0 is a step at $`p+1`$.
- The letter 1 is a step at $`p`$ followed by a step at $`p+1`$.

After either letter the marker moves to $`p+1`$, which is the position of the last step. For a finite word $`v`$ let $`J(v)`$ be the resulting graph, with $`J(\emptyset)=K`$. For $`v\ne\emptyset`$ the *last vertex* of $`J(v)`$ is the vertex added by the last step. If $`v`$ is a prefix of $`v'`$ then $`J(v)\subseteq J(v')`$. For an infinite word $`w`$ let $`G_w`$ be the union of the graphs $`J(v)`$ over all finite prefixes $`v`$ of $`w`$. We write $`|v|`$ for the length of $`v`$ and $`w|t`$ for the prefix of length $`t`$.

**Lemma 3.** Let $`J`$ be a partial tube.

1. $`J`$ is planar, has $`3|V(J)|-7`$ edges and is 3-connected. In every drawing of $`J`$ in the sphere the rim bounds a face $`F`$, and all other faces are triangles.
2. Two vertices that are opposite on the rim at some moment of the construction are not adjacent in $`J`$.
3. If $`T`$ is the vertex set of a triangle of $`J`$, then $`J-T`$ is connected.
4. Let $`J`$ occur in the construction of $`J(v')`$, and suppose that at least two complete letters of $`v'`$ come after $`J`$. Let $`R`$ be the set of vertices added after $`J`$. Then $`R`$ induces a connected graph, and each of the four rim vertices of $`J`$ has a neighbour in $`R`$.

*Proof.* (1) All claims hold for $`K`$. A step adds one vertex and three edges. It can be drawn inside $`F`$, where it creates two triangles and a face bounded by the new rim. Adding a vertex with three neighbours keeps a graph 3-connected. By Whitney's theorem the face boundaries of a 3-connected planar graph do not depend on the drawing.

(2) Opposite rim vertices of $`K`$ are not adjacent. A step at $`q`$ adds a vertex that is not adjacent to $`t_{q+2}`$, which is its opposite vertex, and does not change the pair $`t_{q-1},t_{q+1}`$. No step adds an edge between two old vertices.

(3) This holds for $`K`$. Let $`J`$ arise from $`J'`$ by a step with new vertex $`a`$. If $`a\in T`$, then $`J-T`$ arises from the 3-connected graph $`J'`$ by deleting two vertices. If $`a\notin T`$, then $`J'-T`$ is connected by induction, and $`a`$ has a neighbour in it, because the neighbours $`t_{q-1}`$ and $`t_{q+1}`$ of $`a`$ are not adjacent and so $`T`$ is not the neighbourhood of $`a`$.

(4) In the construction of $`J(v')`$ a step at $`q`$ is always followed by a step at $`q`$ or at $`q+1`$. In both cases the new vertex is adjacent to the vertex added just before. So $`R`$ induces a connected graph. Let $`q`$ be the position of the first step after $`J`$. Its new vertex is adjacent to the rim vertices of $`J`$ at positions $`q-1,q,q+1`$. We claim that a step at $`q+1`$ follows later. If the first step after $`J`$ is the second step of a letter 1, the marker is then at $`q`$, and the next letter ends with a step at $`q+1`$. Otherwise the first step begins a letter. If this letter is a 0, it moves the marker to $`q`$, and the next letter ends with a step at $`q+1`$. If it is a 1, its second step is at $`q+1`$. The first step at $`q+1`$ after the step at $`q`$ takes place before position $`q+2`$ is changed. So its new vertex is adjacent to the rim vertex of $`J`$ at position $`q+2`$. ∎

By part 1 every $`G_w`$ is planar, since a countable graph is planar if all its finite subgraphs are planar.

**Lemma 4 (continuations in a planar graph).** Let $`G`$ be planar, let $`y,y'`$ be words of the same length $`n\ge2`$, and let $`\varphi_1:J(vy)\to G`$ and $`\varphi_2:J(vy')\to G`$ be embeddings that agree on $`J(v)`$. Then $`y`$ and $`y'`$ agree in their first $`n-2`$ letters.

*Proof.* Suppose that $`y,y'`$ first differ in letter number $`i\le n-2`$. Let $`J`$ be a partial tube that occurs in the construction of $`J(vy)`$ and of $`J(vy')`$ after the same steps, not earlier than $`J(v)`$ and not later than the end of letter number $`i-1`$. Suppose that $`\varphi_1`$ and $`\varphi_2`$ agree on $`J`$. Let the next steps in the two constructions be at $`q_1`$ and $`q_2`$, with new vertices mapped to $`a_1`$ and $`a_2`$. Then $`q_1=q_2`$, unless $`J`$ is reached at the end of letter $`i-1`$. In that case $`\{q_1,q_2\}=\{p,p+1\}`$ for the current marker $`p`$. We show that $`a_1=a_2`$ and $`q_1=q_2`$. By induction this gives a contradiction at the end of letter $`i-1`$.

Draw the finite graph $`\varphi_1(J(vy))\cup\varphi_2(J(vy'))`$ in the sphere, and identify $`J`$ with its image. Let $`t_0,\dots,t_3`$ be the rim of $`J`$ and $`F`$ the face of $`J`$ bounded by it. The images under $`\varphi_1`$ of the vertices added after $`J`$ lie outside $`J`$, and by Lemma 3(4) they induce a connected graph and have neighbours at all four rim vertices. So they all lie in one face of $`J`$, and this face is $`F`$, because the other faces are triangles. The same holds for $`\varphi_2`$. In particular $`a_1,a_2\in F`$.

The edges from $`a_1`$ to $`t_{q_1-1},t_{q_1},t_{q_1+1}`$ divide $`F`$ into two triangles $`t_{q_1-1}t_{q_1}a_1`$ and $`t_{q_1}t_{q_1+1}a_1`$ and one region bounded by the 4-cycle $`a_1t_{q_1+1}t_{q_1+2}t_{q_1-1}`$. Suppose $`a_2\ne a_1`$. The vertex $`a_2`$ is adjacent to three rim vertices, and $`t_{q_1}`$ is one of them, because $`q_2-q_1\in\{-1,0,1\}`$. So $`a_2`$ lies in one of the two triangles. But each of these has only two rim vertices on its boundary, a contradiction. Hence $`a_1=a_2`$.

Suppose $`q_1\ne q_2`$. Then $`a_1`$ is adjacent to all four rim vertices, and $`F`$ is divided into four triangles. Consider $`J`$ together with the first step of $`J(vy)`$ after it. At least two complete letters come after this step, since $`q_1\neq q_2`$ happens at letter $`i\le n-2`$. By Lemma 3(4) the images under $`\varphi_1`$ of the vertices added later induce a connected graph with neighbours at the four vertices $`a_1,t_{q_1+1},t_{q_1+2},t_{q_1-1}`$. These images lie in $`F`$, hence in one of the four triangles, a contradiction. ∎

**Lemma 5 (splits of a tube).** Let $`|v|\ge2`$ and $`J=J(v)`$. Let $`V(J)`$ be the disjoint union of $`Z,X_1,X_2`$, where $`X_1,X_2`$ are not empty, there is no edge between $`X_1`$ and $`X_2`$, and $`e_J(X_i)+e_J(X_i,Z)\le3|X_i|`$ for $`i=1,2`$. Then $`X_1`$ or $`X_2`$ consists of the last vertex of $`J`$ only.

*Proof.* *The end of the tube.* Let $`p`$ be the final marker and $`\ell=t_p`$ the last vertex. The step before the last one was at position $`p-1`$: it is the first step of the last letter if this letter is 1, and the last step of the letter before if it is 0. Let $`u=t_{p-1}`$ be the vertex added there. Just before this step let the rim be $`d,c,s,o`$ at the positions $`p-1,p,p+1,p+2`$. The last two steps are at $`p-1`$ and $`p`$. So the final rim is $`u,\ell,s,o`$, and

```math
N(\ell)=\{u,c,s\},\qquad N(u)=\{o,d,c,\ell\}.
```

By Lemma 3(2), $`d`$ is not adjacent to $`s`$ and $`c`$ is not adjacent to $`o`$. Hence for the two pairs of opposite vertices of the final rim we have

```math
N(u)\cap N(s)=\{o,c,\ell\},\qquad N(\ell)\cap N(o)=\{u,s\}.
```

We refer to these two equations as (†).

*The graph on $`Z`$.* Since $`J`$ is 3-connected, $`|Z|\ge3`$. By Lemma 3(1),

```math
3|V(J)|-7=e_J(Z)+\sum_{i=1,2}\bigl(e_J(X_i)+e_J(X_i,Z)\bigr)\le e_J(Z)+3|X_1|+3|X_2| ,
```

so $`e_J(Z)\ge3|Z|-7`$. Fix a drawing of $`J`$ and consider the drawing of $`J[Z]`$ in it. A component $`D`$ of $`J-Z`$ lies in one face of $`J[Z]`$, and its neighbours in $`Z`$ are on the boundary of this face.

This face is not bounded by a triangle. Otherwise let $`T`$ be the vertex set of the triangle. In $`J-T`$ there is no path from $`D`$ to the remaining vertices. There are remaining vertices, because $`J-Z`$ has at least two components. This contradicts Lemma 3(3).

If $`|Z|\ge4`$, add edges to the drawing of $`J[Z]`$ until it is a triangulation of the sphere. This has $`3|Z|-6`$ edges, so at most one edge was added. A triangulation with at least four vertices is 3-connected. So $`J[Z]`$ is a triangulation, or it is a triangulation without one edge and has exactly one face $`Q`$ that is not a triangle, and $`Q`$ is bounded by a 4-cycle. The first case is impossible, and in the second case $`X_1\cup X_2`$ lies in $`Q`$. If $`|Z|=3`$, then $`J[Z]`$ is not a triangle, since otherwise both faces would be bounded by triangles. So it is a path with two edges. It has only one face, which we also call $`Q`$. In both cases $`J[Z]`$ is connected, so $`Q`$ is an open disc. All components of $`J-Z`$ lie in $`Q`$, and every edge of $`J`$ that runs inside $`Q`$ has an end in $`X_1\cup X_2`$.

*A face that meets both sides.* We claim that some face of $`J`$ has vertices of $`X_1`$ and of $`X_2`$ on its boundary. Every face $`f\subseteq Q`$ of $`J`$ has a vertex of $`X_1\cup X_2`$ on its boundary. Otherwise the boundary of $`f`$ would contain no point of $`Q`$, so $`f`$ would be open and closed in $`Q`$, and $`f=Q`$ would contain vertices. For $`i=1,2`$ let $`Y_i`$ be the union of the sets $`\bar f\cap Q`$ over all faces $`f\subseteq Q`$ of $`J`$ with a vertex of $`X_i`$ on the boundary. The sets $`Y_1,Y_2`$ are not empty, closed in $`Q`$, and cover $`Q`$. Since $`Q`$ is connected, there is a point in $`Y_1\cap Y_2`$. So there are faces $`f_1,f_2`$, where $`f_i`$ has a vertex of $`X_i`$ on its boundary, such that $`f_1=f_2`$ or the boundaries of $`f_1,f_2`$ share a vertex or an edge that lies in $`Q`$. In the first case we are done. In the second case the boundaries share a vertex $`x\in X_1\cup X_2`$, since a vertex in $`Q`$ is of this kind and an edge in $`Q`$ has such an end. If $`x\in X_1`$, then $`f_2`$ is the desired face. If $`x\in X_2`$, then $`f_1`$ is.

Let $`f`$ be such a face, with $`x_1\in X_1`$ and $`x_2\in X_2`$ on its boundary. Since $`x_1,x_2`$ are not adjacent, $`f`$ is not a triangle. So $`f=F`$, and $`x_1,x_2`$ are opposite on the final rim of $`J`$. The other two rim vertices $`r,r'`$ are adjacent to both $`x_1`$ and $`x_2`$, so they belong to $`Z`$. They lie on the boundary of $`Q`$, and they are not adjacent by Lemma 3(2).

*Conclusion.* Suppose $`|Z|\ge4`$. Then $`r,r'`$ are opposite on the 4-cycle that bounds $`Q`$. The other two vertices of this cycle lie in $`Z`$ and are common neighbours of $`r,r'`$. Together with $`x_1,x_2`$ this makes four common neighbours of $`r,r'`$, against (†).

So $`|Z|=3`$, and $`J[Z]`$ is a path. Its ends are $`r,r'`$. Let $`m`$ be its middle vertex. Now $`r,r'`$ have the three common neighbours $`x_1,x_2,m`$. By (†) this means $`\{r,r'\}=\{u,s\}`$, $`\{x_1,x_2\}=\{o,\ell\}`$ and $`m=c`$. Hence $`Z=\{u,c,s\}=N(\ell)`$, and $`\{\ell\}`$ is a component of $`J-Z`$. Let $`\ell\in X_1`$, say. If $`X_1\ne\{\ell\}`$, then $`J-Z`$ has at least three components. Each of them has all three vertices of $`Z`$ as neighbours, because $`J`$ is 3-connected. Contracting them gives a $`K_{3,3}`$ minor in the planar graph $`J`$, a contradiction. So $`X_1=\{\ell\}`$. ∎

## 4. The graph $`U`$

Fix a function $`g:\{0,1,2,\dots\}\to\{0,1,2,\dots\}`$. We construct a universal graph $`U=U(g)`$ in which a copy of $`J(v)`$ determines the next $`g(|v|)`$ letters.

**Chains.** Put $`S_0=\emptyset`$. A *chain of level* $`j\ge1`$ is a tuple $`C=(S_1\subseteq S_2\subseteq\dots\subseteq S_{j+1};H)`$, where $`S_{j+1}`$ is a finite set of natural numbers and $`H=H_C`$ is a planar graph with vertex set $`S_{j+1}`$, such that the following holds.

- (C1) The sets $`S_1,\dots,S_j`$ are strong in $`H`$.
- (C2) Let $`1\le i\le j`$, let $`\chi:J(v)\to H[S_i]`$ be an embedding, and put $`m=g(|v|)+2`$. If $`\chi`$ extends to an embedding $`J(vy)\to H`$ for some $`y`$ of length $`m`$, then $`\chi`$ extends to an embedding $`J(vy')\to H[S_{i+1}]`$ for some $`y'`$ of length $`m`$.

For $`1\le i\le j`$ the *restriction* $`C|i=(S_1\subseteq\dots\subseteq S_{i+1};H[S_{i+1}])`$ is a chain of level $`i`$. This follows from Lemma 1(3) and because an extension in $`H[S_{i+1}]`$ is an extension in $`H`$. Write $`D\le C`$ if $`D`$ is a restriction of $`C`$. In particular $`C=C|j\le C`$. The restrictions of a chain are linearly ordered by $`\le`$, with one of each level $`1,\dots,j`$.

**Definition.** The vertices of $`U`$ are the pairs $`(x,C)`$, where $`C`$ is a chain of some level $`j`$ and $`x\in S_j\setminus S_{j-1}`$. Two vertices $`(x,C)`$ and $`(y,D)`$ are adjacent if $`D\le C`$ and $`xy\in E(H_C)`$, or $`C\le D`$ and $`xy\in E(H_D)`$.

There are countably many chains, so $`U`$ is countable. For a chain $`C`$ let $`W_C`$ be the finite set of vertices $`(x,D)`$ of $`U`$ with $`D\le C`$. Put $`W_\emptyset=\emptyset`$, and regard $`\emptyset`$ as a chain of level 0 below all others. If $`C`$ has level $`j`$, the projection $`(x,D)\mapsto x`$ is an isomorphism from $`U[W_C]`$ to $`H_C[S_j]`$. Indeed each $`x\in S_j`$ lies in exactly one set $`S_i\setminus S_{i-1}`$ with $`1\le i\le j`$, and the graphs $`H_D`$ with $`D\le C`$ are induced subgraphs of $`H_C`$.

**Lemma 6.** $`U`$ is universal.

*Proof.* Let $`G`$ be a planar graph. We may assume that $`V(G)`$ is a set of natural numbers. Let $`S_1`$ be a strong set in $`G`$. Given $`S_i`$, there are only finitely many pairs $`(v,\chi)`$ where $`\chi:J(v)\to G[S_i]`$ is an embedding, because $`|v|<|V(J(v))|\le|S_i|`$. For each pair for which $`\chi`$ extends to an embedding $`J(vy)\to G`$ with $`|y|=g(|v|)+2`$, choose one such extension. By Lemma 1(1) there is a strong set $`S_{i+1}`$ in $`G`$ that contains $`S_i`$, the images of all chosen extensions, and the least vertex of $`G`$ outside $`S_i`$ if there is one. Then $`\bigcup_iS_i=V(G)`$, and $`C_i=(S_1\subseteq\dots\subseteq S_{i+1};G[S_{i+1}])`$ is a chain of level $`i`$ with $`C_i=C_j|i`$ for $`i\le j`$. Map each $`x\in S_i\setminus S_{i-1}`$ to $`(x,C_i)`$. This map is injective. Let $`xx'`$ be an edge of $`G`$ with $`x\in S_i\setminus S_{i-1}`$, $`x'\in S_j\setminus S_{j-1}`$ and $`i\le j`$. Then $`C_i\le C_j`$ and $`xx'\in E(H_{C_j})`$, so the images are adjacent. ∎

**Lemma 7.**

1. Let $`E`$ be a chain or $`\emptyset`$, and let $`X`$ be a finite set of vertices of $`U`$ outside $`W_E`$. Then $`e_U(X)+e_U(X,W_E)\le3|X|`$.
2. Let $`|v|\ge2`$, and let $`\varphi:J(v)\to U`$ be an embedding. Then there is a chain $`C`$ such that $`\varphi`$ maps all vertices of $`J(v)`$ except possibly the last one into $`W_C`$.

*Proof.* (1) We use induction on $`|X|`$. The case $`X=\emptyset`$ is clear. Let $`X\neq\emptyset`$. Among the chains $`C`$ for which $`X`$ contains a vertex $`(x,C)`$ choose a maximal one with respect to $`\le`$. Let $`j`$ be its level and $`X_C`$ the set of all vertices of the form $`(x,C)`$ in $`X`$. Let $`(y,D)\in X\cup W_E`$ be adjacent to a vertex of $`X_C`$. If $`C\le D`$ and $`C\ne D`$, then $`(y,D)\notin X`$ by the choice of $`C`$, so $`D\le E`$. But then $`C\le E`$ and $`X_C\subseteq W_E`$, which is false. So $`D\le C`$. The projection maps $`X_C`$ to a set $`X'\subseteq S_j\setminus S_{j-1}`$ and the vertices $`(y,D)`$ with $`D\le C`$, $`D\ne C`$ injectively to $`S_{j-1}`$. It follows that

```math
e_U(X_C)+e_U\bigl(X_C,(X\setminus X_C)\cup W_E\bigr)\le e_{H_C}(X')+e_{H_C}(X',S_{j-1})\le3|X_C| ,
```

because $`S_{j-1}`$ is strong in $`H_C`$ by (C1), and $`S_0=\emptyset`$ is strong in every planar graph. Add the induction hypothesis for $`X\setminus X_C`$.

(2) Let $`I`$ be the image of $`\varphi`$. Let $`I^-`$ be $`I`$ without the image of the last vertex. Suppose that $`I^-`$ contains vertices $`a=(x,A)`$ and $`b=(y,B)`$ for which neither $`A\le B`$ nor $`B\le A`$. Let $`E`$ be the largest common restriction of $`A`$ and $`B`$, or $`\emptyset`$ if there is none. Let $`A'\le A`$ be the restriction whose level is one larger than that of $`E`$. It exists because $`A\not\le B`$. Put

```math
Z=I\cap W_E,\qquad X_1=\{(x',D)\in I:A'\le D\},\qquad X_2=I\setminus(Z\cup X_1).
```

Since $`A'\not\le E`$, the sets $`Z`$ and $`X_1`$ are disjoint. We have $`a\in X_1`$. Moreover $`b\notin X_1`$, since $`A'\le B`$ would contradict the choice of $`E`$, and $`b\notin Z`$, since $`B\le E`$ would give $`B\le A`$. So $`b\in X_2`$.

There is no edge between $`X_1`$ and $`X_2`$. For let $`(x',D)\in X_1`$ be adjacent to $`(y',D')\in I\setminus X_1`$. Then $`D\le D'`$ is impossible, since it would give $`A'\le D'`$. So $`D'\le D`$. Both $`A'`$ and $`D'`$ are restrictions of $`D`$, and $`A'\not\le D'`$. So $`D'`$ is a restriction of $`A'`$ of smaller level, hence $`D'\le E`$ and $`(y',D')\in Z`$. (If $`E=\emptyset`$, there is no such $`D'`$.)

By (1), $`e_U(X_i)+e_U(X_i,Z)\le3|X_i|`$. The same inequalities hold for the preimages in $`J(v)`$, because $`\varphi`$ maps edges to edges. By Lemma 5 one of $`X_1,X_2`$ consists of the image of the last vertex only. This contradicts $`a,b\in I^-`$.

So the chains that occur in $`I^-`$ are pairwise comparable. Let $`C`$ be the largest one. ∎

**Lemma 8 (commitment).** Let $`v`$ be a finite word and $`\varphi:J(v)\to U`$ an embedding. There is a word $`c(\varphi)`$ of length $`g(|v|)`$ such that the following holds. If $`\varphi`$ extends to an embedding $`J(vy)\to U`$ with $`|y|=g(|v|)+3`$, then $`c(\varphi)`$ is a prefix of $`y`$.

*Proof.* If there is no such extension, any word will do. Let $`\varphi_1:J(vy_1)\to U`$ and $`\varphi_2:J(vy_2)\to U`$ be two such extensions. We have to show that $`y_1`$ and $`y_2`$ agree in the first $`g(|v|)`$ letters. Put $`m=g(|v|)+2`$, and let $`y_i^-`$ consist of the first $`m`$ letters of $`y_i`$. The graph $`J(vy_i^-)`$ does not contain the last vertex of $`J(vy_i)`$. So Lemma 7(2) gives a chain $`C_i`$ such that $`\varphi_i`$ maps $`J(vy_i^-)`$ into $`W_{C_i}`$.

In particular the chains that occur in the image of $`\varphi`$ are restrictions of $`C_1`$ and of $`C_2`$. Let $`C`$ be the largest one, and let $`j`$ be its level. Then $`C\le C_1`$ and $`C\le C_2`$, and $`\varphi`$ maps $`J(v)`$ into $`W_C`$. Let $`\chi:J(v)\to H_C[S_j]`$ be $`\varphi`$ followed by the projection. The map $`\varphi_i`$ on $`J(vy_i^-)`$ followed by the projection is an embedding in $`H_{C_i}`$ that extends $`\chi`$. By (C2) for the chain $`C_i`$, with $`i`$ there replaced by $`j`$, there is a word $`y_i'`$ of length $`m`$ such that $`\chi`$ extends to an embedding $`J(vy_i')\to H_{C_i}[S_{j+1}]=H_C`$.

Now apply Lemma 4 three times. In the planar graph $`H_{C_i}`$ it shows that $`y_i^-`$ and $`y_i'`$ agree in the first $`m-2=g(|v|)`$ letters, for $`i=1,2`$. In the planar graph $`H_C`$ it shows the same for $`y_1'`$ and $`y_2'`$. ∎

## 5. Proof of the theorem

Let $`V`$ be a universal graph in which every three vertices have only finitely many common neighbours, for example the one from Lemma 2. Let $`\psi_1,\psi_2,\dots`$ be all embeddings $`K\to V`$. For $`n\ge1`$ and $`t\ge0`$ let $`N_n(t)`$ be the number of pairs $`(v,\theta)`$ where $`|v|=t`$ and $`\theta:J(v)\to V`$ is an embedding that extends $`\psi_n`$. This number is finite, because the image of each new vertex is a common neighbour of the images of three vertices that were there before. Choose $`g`$ with

```math
2^{g(t)}\ge\max_{1\le n\le t}N_n(t)\qquad(t\ge1)
```

and let $`U=U(g)`$. This graph is universal by Lemma 6.

Suppose that a universal graph $`W`$ is contained in both. Let $`\alpha:W\to U`$ and $`\beta:W\to V`$ be embeddings. For each infinite word $`w`$ choose an embedding $`\theta_w:G_w\to W`$. For $`n\ge1`$ let $`A_n`$ be the set of all $`w`$ such that $`\beta\circ\theta_w`$ extends $`\psi_n`$. Every infinite word belongs to some $`A_n`$.

Fix $`n`$ and let $`t\ge n`$. For $`w\in A_n`$ let $`v=w|t`$, and let $`\theta`$ be the restriction of $`\theta_w`$ to $`J(v)`$. Then $`\beta\circ\theta`$ extends $`\psi_n`$. Since $`\beta`$ is injective, there are at most $`N_n(t)`$ possibilities for the pair $`(v,\theta)`$. The embedding $`\alpha\circ\theta:J(v)\to U`$ extends to $`J(w|(t+g(t)+3))`$, by means of $`\alpha\circ\theta_w`$. By Lemma 8 the prefix of $`w`$ of length $`t+g(t)`$ is $`v`$ followed by $`c(\alpha\circ\theta)`$. So it is determined by $`(v,\theta)`$.

Hence the words in $`A_n`$ have at most $`N_n(t)`$ different prefixes of length $`t+g(t)`$. In the product measure on $`\{0,1\}^{\mathbb N}`$, in which all letters are independent and fair, the outer measure of $`A_n`$ is at most

```math
N_n(t)\,2^{-t-g(t)}\le2^{-t}.
```

This holds for all $`t\ge n`$, so $`A_n`$ has measure zero. But the sets $`A_1,A_2,\dots`$ cover $`\{0,1\}^{\mathbb N}`$, which has measure one. This contradiction proves the theorem. ∎

## 6. Remarks

**The question.** If $`U_0`$ were a graph as in the question, it would be universal and contained in both $`U`$ and $`V`$.

**The word "minimal".** Problem 34.1 of the [MATRIX–IBS list](https://dimag.ibs.re.kr/home/cook/wp-content/uploads/sites/14/2026/09/Open_Problems_Matrix_IBS_2023-tinyupdate2026.pdf#page=25) cites the question above in the short form "Is there a minimal graph $`U`$ (under subgraph relation) that contains every planar graph as a subgraph?" If this is read as asking for a universal graph from which nothing can be removed, the answer is no for a simple reason. Let $`U`$ be universal and let $`e`$ be an edge or a vertex of $`U`$. For every planar $`G`$ the disjoint union of two copies of $`G`$ is planar, so $`U`$ contains two disjoint copies of $`G`$, and one of them avoids $`e`$. So $`U`$ without $`e`$ is universal. We do not treat a third reading, which asks for a universal graph that is contained in each of its universal subgraphs.
