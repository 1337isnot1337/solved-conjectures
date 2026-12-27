# A bounded-degree graph containing all planar graphs of bounded degree

Claude and Cinna Davis · 27 December 2026

**Status: already solved elsewhere.** [Shalunov's collection](https://github.com/shalunov/math/blob/dcef74e6c6023c21e3714eb97601885e48733bd0/invariants-and-universality/Source/planar-bounded-hosts.tex) proved this theorem in a stronger form, with every planar graph as an *induced* subgraph. It was pushed to GitHub on 23 December 2026 at 00:20:13 UTC, four days before this note. Both proofs use a triangulation of bounded degree, circle packing, the ring lemma and dyadic squares. This note was written before we knew of that proof and claims no priority.

**Question** (Huynh, Mohar, Šámal, Thomassen and Wood, [*Universality in minor-closed graph classes*, final remarks](https://arxiv.org/pdf/2109.00327v2#page=78)). If a graph $`U`$ contains all planar graphs with maximum degree 3, must $`U`$ have infinite maximum degree? Or is there a graph with bounded maximum degree that contains all of them? The same is asked with 3 replaced by any constant.

As in that paper, graphs are simple and finite or countably infinite. "Contains" refers to subgraphs, not necessarily induced.

**Theorem 1.** For every integer $`\Delta\ge1`$ there is a countable graph of finite maximum degree that contains every countable planar graph of maximum degree at most $`\Delta`$.

So $`U`$ can have bounded degree, for 3 and for every other constant.

## The host graph

For an integer $`c\ge1`$ let $`U_c`$ be the graph with vertex set $`\mathbb Z^3`$ in which two distinct vertices $`(k,a,b)`$ and $`(k',a',b')`$ are adjacent when $`|k-k'|\le c`$ and, with $`K=\max(k,k')`$,

```math
|2^ka-2^{k'}a'|\le5\cdot2^K\quad\text{and}\quad|2^kb-2^{k'}b'|\le5\cdot2^K.\tag{1}
```

The vertex $`(k,a,b)`$ stands for the dyadic square $`[2^ka,2^k(a+1))\times[2^kb,2^k(b+1))`$. Adjacent squares have comparable sizes and lie close to each other.

Fix $`(k,a,b)`$ and $`k'`$. By (1) the integer $`a'`$ lies in an interval of length $`10\cdot2^{K-k'}\le10\cdot2^c`$, and so does $`b'`$. Hence $`U_c`$ has maximum degree less than $`(2c+1)(10\cdot2^c+1)^2`$.

**Theorem 2.** For every $`\Delta`$ there is $`c`$ such that $`U_c`$ contains every connected countable planar graph of maximum degree at most $`\Delta`$.

Theorem 1 follows. A countable graph has countably many components, so the disjoint union of countably many copies of $`U_c`$ contains every countable planar graph of maximum degree at most $`\Delta`$.

## Step 1. A triangulation of bounded degree

A *triangulation* is a finite simple graph with at least four vertices, embedded in the sphere, in which every face is bounded by a triangle.

**Lemma 1.** Let $`G`$ be a finite connected planar graph with at least three vertices and maximum degree at most $`\Delta`$. Then $`G`$ is a subgraph of a triangulation $`T`$ of maximum degree at most $`D=\max(3\Delta,7)`$ that has a face with no vertex in $`V(G)`$.

*Proof.* Embed $`G`$ in the sphere. Since $`G`$ is connected, each face $`f`$ is an open disc bounded by a closed walk $`v_0v_1\dots v_{\ell-1}`$. Here $`\ell\ge3`$, because $`G`$ is simple, connected and different from a single edge. Fill every face as follows.

*Collar.* Draw a cycle $`c_0c_1\dots c_{\ell-1}`$ inside $`f`$ and join $`c_i`$ to $`v_i`$ and $`v_{i+1}`$, with indices modulo $`\ell`$. The region between the walk and the cycle is divided into the triangles $`c_iv_iv_{i+1}`$ and $`c_ic_{i+1}v_{i+1}`$. Consecutive vertices of the walk are distinct, so no edge is repeated. Each corner of $`f`$ at a vertex $`v`$ gives $`v`$ two new edges. A vertex of degree $`d`$ has $`d`$ corners over all faces, so its degree becomes at most $`3d\le3\Delta`$. Each $`c_i`$ has degree 4 so far.

*Halving.* Let $`c_0\dots c_{m-1}`$ be the innermost cycle so far. If $`m\ge6`$, put $`h=\lceil m/2\rceil\ge3`$ and draw a cycle $`c'_0\dots c'_{h-1}`$ inside it. Join $`c'_j`$ to $`c_{2j},c_{2j+1},c_{2j+2}`$, with indices modulo $`m`$, except that for odd $`m`$ the last vertex $`c'_{h-1}`$ is joined only to $`c_{m-1}`$ and $`c_0`$. The region between the cycles is again divided into triangles. Every old vertex gains at most two edges, and every new one has degree at most 5. Repeat with the new cycle.

*Centre.* If $`m\le5`$, put one vertex inside the cycle and join it to all $`m`$ vertices.

The process ends because $`\lceil m/2\rceil\lt m`$. The new vertices have degree at most 7. All faces are now triangles and the graph is simple. A face at a centre has only new vertices. ∎

## Step 2. Circle packing

**Lemma 2.** For every $`D`$ there is $`\rho\in(0,1]`$ with the following property. Let $`G`$ and $`T`$ be as in Lemma 1. Then there are closed discs $`D_v\subset\mathbb R^2`$ for $`v\in V(T)`$, with pairwise disjoint interiors and radii $`r_v`$, such that $`D_u`$ and $`D_v`$ are tangent for every edge $`uv`$ of $`T`$, and $`r_u\ge\rho r_v`$ whenever $`uv\in E(T)`$ and $`v\in V(G)`$.

*Proof.* The circle packing theorem gives such discs. The neighbours of each vertex appear around its disc in the cyclic order of $`T`$, and any chosen face can be made the unbounded one ([Nachmias, Theorems 3.5 and 3.6](https://arxiv.org/pdf/1812.11224v2#page=34)). Choose the face from Lemma 1 that avoids $`V(G)`$.

Let $`v\in V(G)`$. Then $`v`$ is not on the unbounded face. Its neighbours $`u_1,\dots,u_d`$ in cyclic order satisfy $`3\le d\le D`$, and $`u_iu_{i+1}`$ is an edge of $`T`$ for each $`i`$. So the discs $`D_{u_1},\dots,D_{u_d}`$ form a closed chain of successively tangent discs that surrounds $`D_v`$. By the ring lemma of Rodin and Sullivan ([Nachmias, Lemma 4.2](https://arxiv.org/pdf/1812.11224v2#page=46); [original](https://doi.org/10.4310/jdg/1214441375)), each of them has radius at least $`\rho_dr_v`$, where $`\rho_d>0`$ depends only on $`d`$. Take $`\rho=\min(1,\rho_3,\dots,\rho_D)`$. ∎

## Step 3. Rounding to dyadic squares

*Proof of Theorem 2.* Let $`D=\max(3\Delta,7)`$, take $`\rho`$ from Lemma 2 and put $`c=\lceil\log_2(1/\rho)\rceil+1`$.

**Finite graphs.** Let $`G`$ be a finite connected planar graph of maximum degree at most $`\Delta`$ and let $`w\in V(G)`$. We show that $`U_c`$ contains $`G`$ by an embedding that sends $`w`$ to $`(0,0,0)`$. This is clear if $`G`$ has at most two vertices, since $`(0,0,0)`$ and $`(0,1,0)`$ are adjacent. Otherwise take the discs from Lemma 2. Let $`(x_v,y_v)`$ be the centre of $`D_v`$. Scale and translate so that $`r_w=1`$ and $`(x_w,y_w)=(0,0)`$. For $`v\in V(G)`$ define

```math
k_v=\lfloor\log_2r_v\rfloor,\qquad a_v=\lfloor x_v/2^{k_v}\rfloor,\qquad b_v=\lfloor y_v/2^{k_v}\rfloor,\qquad\varphi(v)=(k_v,a_v,b_v).
```

Then $`\varphi(w)=(0,0,0)`$.

*The map is injective.* Suppose $`u\ne v`$ and $`\varphi(u)=\varphi(v)`$, with common first coordinate $`k`$. Both centres lie in one half-open square of side $`2^k`$, so their distance is less than $`\sqrt2\cdot2^k`$. Both radii are at least $`2^k`$ and the discs have disjoint interiors, so the distance is at least $`2\cdot2^k`$. This is a contradiction.

*Edges go to edges.* Let $`uv\in E(G)`$. Both ends lie in $`V(G)`$, so Lemma 2 gives $`\rho\le r_u/r_v\le1/\rho`$. Hence $`|k_u-k_v|\lt\log_2(1/\rho)+1\le c`$. Let $`K=\max(k_u,k_v)`$. The discs are tangent, so

```math
|x_u-x_v|\le r_u+r_v\lt2^{k_u+1}+2^{k_v+1}\le4\cdot2^K.
```

Both $`x_u-2^{k_u}a_u`$ and $`x_v-2^{k_v}a_v`$ lie in $`[0,2^K)`$. Therefore $`|2^{k_u}a_u-2^{k_v}a_v|\lt5\cdot2^K`$. The second coordinates satisfy the same bound, so (1) holds and $`\varphi(u)\varphi(v)`$ is an edge of $`U_c`$.

**Infinite graphs.** Let $`G`$ be a connected infinite planar graph of maximum degree at most $`\Delta`$ and fix $`w\in V(G)`$. The subgraph $`G_n`$ induced by the vertices at distance at most $`n`$ from $`w`$ is finite, connected and planar. Let $`\varphi_n`$ be an embedding of $`G_n`$ in $`U_c`$ with $`\varphi_n(w)=(0,0,0)`$. If $`v`$ is at distance $`j`$ from $`w`$, then $`\varphi_n(v)`$ is at distance at most $`j`$ from $`(0,0,0)`$ for every $`n\ge j`$. Since $`U_c`$ is locally finite, $`\varphi_n(v)`$ takes only finitely many values. As $`V(G)`$ is countable, a diagonal argument gives a subsequence along which $`\varphi_n(v)`$ is eventually constant for every $`v`$. The limit is injective and maps edges to edges. ∎

## Consequences and remarks

For a graph $`H`$, let $`H^m`$ be the graph on $`V(H)`$ in which distinct vertices at distance at most $`m`$ are adjacent. If $`H`$ has finite maximum degree, so does $`H^m`$.

**Polynomial degree.** The host can be chosen with maximum degree at most $`\Delta^{C}`$ for an absolute constant $`C`$ and all $`\Delta\ge2`$. Take $`c`$ from Theorem 2 for maximum degree 3. Let $`G`$ be a planar graph of maximum degree at most $`\Delta`$. In a plane drawing, replace each vertex $`v`$ of degree at least 4 by a binary tree of depth at most $`\lceil\log_2\Delta\rceil`$ whose leaves take over the edges at $`v`$ in their cyclic order. The new graph $`G'`$ is planar with maximum degree at most 3. Map $`v`$ to the image in $`U_c`$ of the root of its tree. The roots of adjacent vertices are at distance at most $`m=2\lceil\log_2\Delta\rceil+1`$ in $`G'`$. So $`U_c^m`$ contains $`G`$ when $`G`$ is finite and connected, and the infinite case follows as before.

**Drawings with few crossings.** Let $`k\ge0`$. Some graph of finite maximum degree contains every countable graph of maximum degree at most $`\Delta`$ whose finite subgraphs can be drawn in the plane with at most $`k`$ crossings on each edge. For a finite connected graph, make each crossing a new vertex. This gives a planar graph of maximum degree at most $`\max(\Delta,4)`$ in which every original edge has become a path of length at most $`k+1`$. So $`U_c^{k+1}`$ works, with $`c`$ taken for $`\max(\Delta,4)`$.

**Planarity matters.** The source also asks the question for all graphs of maximum degree 3. [Lehner, Theorem 1.2](https://arxiv.org/pdf/2205.12824#page=2) proved that no countable graph of bounded degree contains all of those. Together with Theorem 1 this answers all the questions in that paragraph.

**Shape of the host.** [Dujmović, Joret, Micek, Morin and Wood](https://arxiv.org/abs/2212.02388) proved that planar graphs of maximum degree 5 are not all contained in products $`H\boxtimes P\boxtimes K_s`$ of a graph $`H`$ of bounded degree and bounded treewidth, a path $`P`$ and a fixed complete graph. The host here has a different shape. The point $`(x_v,y_v,r_v)`$ lies in the upper half-space model of hyperbolic 3-space, and $`U_c`$ is a discrete version of that space.
