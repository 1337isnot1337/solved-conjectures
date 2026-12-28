# A nonamenable Cayley graph with one infinite cluster at $`p_u\lt1`$ and a disconnected free minimal spanning forest

## 1. Statement

For a graph $`G`$ let $`G[p]`$ be Bernoulli bond percolation with parameter $`p`$, and let $`p_u(G)`$ be the infimum of the $`p`$ for which $`G[p]`$ has exactly one infinite cluster almost surely. The free minimal spanning forest (FMSF) is defined from independent uniform labels on the edges by deleting every edge that has the largest label in some cycle.

Conjecture 11.18 in Lyons and Peres, *Probability on Trees and Networks* (Benjamini and Schramm, 1998, and Conjecture 6.9 in Lyons, Peres and Schramm, *Minimal spanning forests*, 2006) says: if $`G`$ is quasi-transitive and nonamenable with $`p_u(G)\lt1`$, then the FMSF is a single tree almost surely if and only if $`G[p_u]`$ has a unique infinite cluster almost surely.

**Theorem.** There is a Cayley graph $`G`$ of a finitely generated nonamenable group with $`1/2\le p_u(G)\lt3/5`$ such that $`G[p_u]`$ has exactly one infinite cluster almost surely, and no random spanning tree of $`G`$ has a law invariant under the group. In particular the FMSF of $`G`$ is almost surely not a tree.

So the "if" direction of the conjecture is false. The "only if" direction is a theorem of Lyons, Peres and Schramm.

**The graph.** Let $`B`$ be a finite group of order $`M`$, let $`F_2`$ be free on $`a,b`$, let $`\mathbb Z=\langle z\rangle`$ and put

```math
A=F_2\times\langle z\rangle\times B,\qquad S_0=\{a^{\pm1},b^{\pm1},z^{\pm1}\},\qquad S_A=\{(s,b'):s\in S_0\cup\{1\},\ b'\in B\}\setminus\{1\}.
```

Let $`\Lambda=\mathrm{PSL}_2(\mathbb Z)=\langle\sigma,\tau\mid\sigma^2,\tau^3\rangle`$ and $`\gamma=\sigma\tau`$, a parabolic element of infinite order. Let $`\Gamma`$ be the amalgam of $`A`$ and $`\Lambda`$ in which $`z`$ is identified with $`\gamma`$, and let $`C=\langle z\rangle=\langle\gamma\rangle`$. Take $`G=\mathrm{Cay}(\Gamma,S_A\cup\{\sigma\})`$. This set generates $`\Gamma`$ because $`\tau=\sigma z`$. All statements below hold once $`M`$ is larger than an absolute constant, and "for large $`M`$" always means this.

**Idea.** Contract every coset of $`A`$ to a point. Each coset of $`\Lambda`$ becomes a copy of the Farey tessellation, and percolation at $`p`$ on the Farey tessellation is dual to percolation at $`1-p`$ on the 3-regular tree. There the barrier between infinite clusters disappears continuously at $`p=1/2`$, so at the critical value the cluster is unique. In $`G`$ each coset of $`A`$ has one infinite cluster containing nearly all its vertices. The remaining vertices could create jumps over a barrier, and the proof shows that such jumps are much rarer than branch points of the barriers, uniformly down to the critical value. Because $`\Gamma`$ contains $`F_2\times\mathbb Z`$, it has no invariant random spanning tree.

## 2. Structure of the graph

**Faces, sheets, bridges.** A *face* is a coset $`gA`$ and a *sheet* is a coset $`g\Lambda`$. Every vertex lies in exactly one face and one sheet. Faces and sheets, joined when they intersect, form the Bass–Serre tree $`\mathbb T`$, and a face and a sheet that intersect do so in one coset of $`C`$, called a *line*. Edges with label in $`S_A`$ are *$`A`$-edges* and stay in a face. An edge $`\{x,x\sigma\}`$ is a *bridge*. It stays in a sheet, and each vertex is the endpoint of exactly one bridge.

**Farey tessellation.** $`\Lambda`$ acts simply transitively on the oriented edges of the Farey tessellation of the hyperbolic plane. Let $`h\in\Lambda`$ correspond to the oriented edge from $`h(\infty)`$ to $`h(0)`$, with $`\sigma`$ the map $`w\mapsto-1/w`$ and $`\gamma`$ the map $`w\mapsto w+1`$. Then $`h\sigma`$ is the reversed edge, and $`h\gamma`$ is the next edge from the same cusp $`h(\infty)`$. The two edges $`h,h\gamma`$ are sides of the common triangle $`h(\infty),h(0),h(1)`$. Since $`C`$ is the stabilizer of $`\infty`$, the cusps correspond to the lines $`hC`$. So for each sheet $`P`$:

* the faces that meet $`P`$ (write $`\mathcal F(P)`$ for the set of them) are the cusps of a Farey tessellation, and the bridges in $`P`$ are its edges, with $`(f|g)`$ denoting the bridge between the faces $`f`$ and $`g`$;
* the line $`f\cap P=\{x\gamma^n\}_{n\in\mathbb Z}`$ lists the bridges at the cusp $`f`$ in order, and consecutive ones are sides of a common triangle;
* the dual graph $`T_P`$, with the triangles as vertices and the bridges of $`P`$ as edges, is a 3-regular plane tree.

A *directed bridge* $`\vec e`$ is a bridge $`e`$ of a sheet $`P`$ with a choice of one of the two components of $`T_P\setminus e`$, whose bridges and triangles are said to be *beyond* $`\vec e`$. $`\Gamma`$ acts transitively on directed bridges.

**Cuts.** Let $`\pi`$ be a two-sided infinite path in $`T_P`$. *Then $`\mathcal F(P)`$ is the disjoint union of two nonempty sets, the left and the right faces, such that a bridge $`(f|g)`$ of $`P`$ joins a left face to a right face exactly when it belongs to $`\pi`$.* Each triangle has zero or two sides in $`\pi`$. Start with one triangle and call its corners left or right so that the names differ exactly at the ends of its sides in $`\pi`$. Then go to adjacent triangles, one after the other along the tree $`T_P`$. Two corners of a new triangle already have a name, and because zero or two of its sides are in $`\pi`$ there is exactly one choice for its third corner. The triangles with a given corner form a connected path in $`T_P`$, so each face gets a name only once. Both names occur because $`\pi`$ is not empty.

**Bushes.** For $`f\in\mathcal F(P)`$ let $`B^P_f`$ be the subgraph of $`G`$ induced by $`f`$ and everything attached to $`f`$ through sheets other than $`P`$ (the component containing $`f`$ after all bridges of $`P`$ are removed from $`G`$). $`G`$ is the disjoint union of the bushes $`B^P_f`$, $`f\in\mathcal F(P)`$, together with the bridges of $`P`$.

Let $`\vec e`$ be a directed bridge of $`P`$ with $`e=(L|R)`$. A face in $`\mathcal F(P)`$ is *fresh* for $`\vec e`$ if it differs from $`L`$ and $`R`$ and is a corner of a triangle beyond $`\vec e`$. All bridges of $`P`$ at a fresh face are beyond $`\vec e`$. Let $`\mathrm{Fresh}(\vec e)`$ be the union of the bushes $`B^P_g`$ over fresh $`g`$, and let $`G_{\vec e}`$ be the union of $`B^P_L`$, $`B^P_R`$, $`\mathrm{Fresh}(\vec e)`$ and all bridges beyond $`\vec e`$ (so $`e`$ itself is not included).

**Retractions.** The homomorphisms $`A\to C`$, $`(w,z^n,b')\mapsto\gamma^n`$, and $`\mathrm{id}_\Lambda`$ agree on $`C`$, so they define a homomorphism $`\rho:\Gamma\to\Lambda`$ which is the identity on $`\Lambda`$. For a sheet $`Q=g\Lambda`$ put $`\rho_Q(x)=g\rho(g^{-1}x)`$. This does not depend on the choice of $`g`$, it is the identity on $`Q`$, and it sends the endpoints of an $`A`$-edge to $`y`$ and $`y\gamma^j`$ with $`|j|\le1`$, and the endpoints of a bridge to $`y`$ and $`y\sigma`$.

## 3. Percolation inside the faces

From here on $`1/2\le p\le3/5`$ unless something else is said, and $`\omega`$ is the set of open edges. Set $`\theta=(1-p)^{2M-1}\le2^{-(2M-1)}`$.

**Isoperimetry.** Let $`W`$ be a finite set of vertices of $`G`$ and $`\partial_AW`$ the set of $`A`$-edges with exactly one endpoint in $`W`$. Then $`|\partial_AW|\ge2M|W|`$. It is enough to prove this for $`W`$ in one face, identified with $`A`$. For $`x\in F_2\times\mathbb Z`$ let $`w_x\in[0,1]`$ be the fraction of $`\{x\}\times B`$ that lies in $`W`$. Counting edges between different fibres,

```math
|\partial_AW|\ \ge\ M^2\sum_{\{x,y\}}\bigl(w_x(1-w_y)+w_y(1-w_x)\bigr)\ \ge\ M^2\sum_{\{x,y\}}|w_x-w_y|\ \ge\ 2M^2\sum_xw_x=2M|W|,
```

where the sums run over the edges of $`\mathrm{Cay}(F_2\times\mathbb Z,S_0)`$. The last step is the co-area formula together with the fact that a finite set $`U`$ in this graph has at least $`2|U|`$ boundary edges, already inside the copies of the 4-regular tree.

**Good and bad vertices.** For large $`M`$, almost surely each face $`f`$ contains exactly one infinite open $`A`$-cluster $`K_f`$ (proved below). A vertex is *good* if it lies in some $`K_f`$ and *bad* if its open $`A`$-cluster is finite. $`\mathrm{Bad}`$ is the set of bad vertices. A *blob* is a connected component of the subgraph of $`G`$ induced by $`\mathrm{Bad}`$ (adjacency in $`G`$, through open or closed edges). Every neighbour in $`G`$ of a blob that is not in the blob is good. If $`W`$ is a finite union of blobs then every edge in $`\partial_AW`$ is closed, since it joins a bad vertex to a good one.

$`G`$ is regular of degree $`7M`$, so there are at most $`(7eM)^n`$ connected sets of $`n`$ vertices containing a given vertex. Put $`\varepsilon=100M2^{-M}`$. For large $`M`$ and every vertex $`x`$

```math
\sum_{W\ni x,\ W\text{ finite connected}}\theta^{|W|/2}\ \le\ \sum_{n\ge1}\bigl(7eM\,2^{1/2-M}\bigr)^n\ \le\ \varepsilon .\tag{3.1}
```

**Lemma 1.** For large $`M`$: (a) $`P(X\subset\mathrm{Bad})\le\varepsilon^{|X|}`$ for every finite set $`X`$ of vertices. (b) All blobs are finite almost surely. (c) Each face has exactly one infinite open $`A`$-cluster almost surely.

*Proof.* (a) Let $`W`$ be the union of the open $`A`$-clusters of the points of $`X`$. If $`X\subset\mathrm{Bad}`$ then $`W`$ is finite, $`\partial_AW`$ is closed, and $`W`$ is a disjoint union of connected sets that each meet $`X`$. The probability that $`\partial_AW`$ is closed is at most $`\theta^{|W|}\le\theta^{|X|/2}\theta^{|W|/2}`$. Summing over the possible $`W`$ and using (3.1), the probability is at most $`\theta^{|X|/2}(1+\varepsilon)^{|X|}\le\varepsilon^{|X|}`$.

(b) By (a) and the count of connected sets, the blob of a given vertex has at least $`n`$ vertices with probability at most $`(7eM\varepsilon)^n`$.

(c) By (a) with $`|X|=1`$ and ergodicity there is an infinite $`A`$-cluster in each face. For uniqueness, any two vertices of $`A`$ lie in a common subgraph $`\ell\times\langle z\rangle\times B`$, where $`\ell`$ is a two-sided infinite geodesic in the Cayley tree of $`F_2`$. This subgraph is isomorphic to $`H=\mathrm{Cay}(\mathbb Z^2\times B,\{(s,b'):s\in\{0,\pm e_1,\pm e_2\}\}\setminus\{0\})`$. For $`x\in\mathbb Z^2`$ let $`E_x`$ be the event that any two vertices in the fibres over $`x`$ and its four neighbours, one of which lies over $`x`$, are joined by an open path of length two whose middle vertex lies over $`x`$. Two such vertices have at least $`M-2`$ common neighbours over $`x`$, so $`1-P(E_x)\le5M^2(3/4)^{M-2}`$. The events $`E_x`$ have finite range of dependence, so for large $`M`$ they dominate a supercritical site percolation of density as close to 1 as we like (Liggett, Schonmann and Stacey). Hence a given vertex of $`H`$ is in an infinite cluster of $`H[p]`$ with probability at least $`0.9`$. $`H`$ is an amenable Cayley graph, so this infinite cluster is unique (Burton and Keane). Therefore any two vertices of a face are joined inside the face with probability at least $`0.8`$. Now apply Theorem 4.1 of Lyons and Schramm (*Indistinguishability of percolation clusters*) to the Cayley graph $`\mathrm{Cay}(A,S_A)`$. Bernoulli percolation is ergodic and insertion tolerant, so connection probabilities bounded away from zero imply that the infinite cluster is unique. $`\square`$

**Stable events.** For a finite set $`W`$ let $`E(W)`$ be the set of edges with at least one endpoint in $`W`$. An event $`\mathcal D`$ is *stable* if, whenever $`\omega\in\mathcal D`$, $`W`$ is a finite union of blobs of $`\omega`$, and $`\omega'`$ agrees with $`\omega`$ outside $`E(W)`$ and has all bridges in $`E(W)`$ closed, then $`\omega'\in\mathcal D`$ (up to null sets).

**Lemma 2.** If $`\mathcal D`$ is stable and $`W`$ is a finite set of vertices, then

```math
P\bigl(\mathcal D,\ W\text{ is a union of blobs}\bigr)\le\theta^{|W|}P(\mathcal D),\qquad\text{and}\qquad P(\mathcal D,\ x\in\mathrm{Bad})\le\varepsilon P(\mathcal D)\ \text{ for every vertex }x .
```

*Proof.* Let $`O`$ be the event, depending only on the edges outside $`E(W)`$, that some choice of the edges in $`E(W)`$ gives a configuration in $`\mathcal D`$ for which $`W`$ is a union of blobs. The event on the left of the first inequality is contained in $`O\cap\{\partial_AW\text{ closed}\}`$, so its probability is at most $`(1-p)^{2M|W|}P(O)`$. By stability, $`O`$ together with the event that all bridges in $`E(W)`$ are closed is contained in $`\mathcal D`$. There are at most $`|W|`$ such bridges, so $`(1-p)^{|W|}P(O)\le P(\mathcal D)`$. For the second inequality sum over the connected sets $`W\ni x`$ and use (3.1). $`\square`$

**Lemma 3.** Let $`H`$ be a subgraph of $`G`$ that consists of full faces (with all their $`A`$-edges) and some bridges between them, and let $`f\ne g`$ be faces in $`H`$. The event that $`K_f`$ and $`K_g`$ are not joined by an open path in $`H`$ is stable. Intersections of stable events are stable.

*Proof.* Let $`\omega,W,\omega'`$ be as in the definition. Let $`v\notin W`$ be a vertex of a face $`f`$ that is bad in $`\omega`$. The open $`A`$-cluster of $`v`$ in $`\omega'`$ does not reach $`W`$: the last vertex before $`W`$ on a path from $`v`$ would be a neighbour of $`W`$, hence good in $`\omega`$, and joined to $`v`$ by $`A`$-edges that are open in $`\omega`$. So this cluster is the same as in $`\omega`$ and is finite. It follows that the infinite $`A`$-cluster of $`f`$ in $`\omega'`$ contains $`K_f(\omega)`$ and is contained in $`K_f(\omega)\cup W`$.

Suppose $`K_f(\omega')`$ and $`K_g(\omega')`$ are joined by an $`\omega'`$-open path in $`H`$. No bridge touching $`W`$ is open in $`\omega'`$, so each maximal piece of the path inside $`W`$ stays in one face $`h`$, and the vertices before and after it are neighbours of $`W`$ in $`h`$, so they lie in $`K_h(\omega)`$. Replace the piece by an $`\omega`$-open path in $`K_h(\omega)`$. A piece at the beginning of the path can be deleted, because the next vertex lies in $`K_f(\omega)`$, and similarly at the end. All edges used outside $`W`$ have the same state in $`\omega`$. So $`K_f(\omega)`$ and $`K_g(\omega)`$ are joined in $`H`$ by an $`\omega`$-open path. $`\square`$

## 4. Barriers

Let $`\Sigma`$ be the set of bridges $`e=(L|R)`$ for which $`K_L`$ and $`K_R`$ lie in different clusters of $`G[p]`$. If $`e\in\Sigma`$ then $`e`$ is closed or has a bad endpoint. For a directed bridge $`\vec e`$ let $`I(\vec e)`$ be the event that $`K_L`$ and $`K_R`$ are not joined by an open path in $`G_{\vec e}`$. Its probability does not depend on $`\vec e`$, and we write

```math
a=a(p)=P\bigl(I(\vec e)\bigr).
```

If $`e\in\Sigma`$ then $`I(\vec e)`$ holds for both directions of $`e`$. The event $`I(\vec e)`$ is decreasing in $`\omega`$, because its complement says that there is an open path in $`G_{\vec e}`$ from an infinite open $`A`$-cluster of $`L`$ to one of $`R`$.

**Lemma 4.** (a) At each triangle of a sheet, the number of its three bridges that lie in $`\Sigma`$ is 0, 2 or 3. (b) $`G[p]`$ has a unique infinite cluster if and only if $`\Sigma=\varnothing`$, and $`P(\Sigma=\varnothing)\in\{0,1\}`$. (c) If $`G[p]`$ has a unique infinite cluster, so does $`G[p']`$ for $`p'\gt p`$ in $`[1/2,3/5]`$. (d) For large $`M`$, $`1/2\le p_u(G)\lt3/5`$.

*Proof.* (a) "In the same cluster" is an equivalence relation on the three sets $`K_f`$ at the corners. (b) If $`\Sigma=\varnothing`$, all $`K_f`$ are in one cluster because any two faces are linked by a chain of bridges. Every other cluster consists of bad vertices, so it lies in a blob and is finite. The converse is clear, and the probability is 0 or 1 by ergodicity. (c) In the standard coupling $`K_f`$ and the clusters increase with $`p`$, so if all $`K_f`$ are joined at $`p`$ they are joined at $`p'`$. By (b) this gives uniqueness.

(d) *Upper bound.* Let $`p`$ be close to $`3/5`$, say $`p\in[0.59,0.6]`$, and suppose $`I(\vec e)`$ holds. The argument in (a), applied to connections inside $`G_{\vec e}`$, gives an infinite path in $`T_P`$ that starts at $`e`$, goes beyond $`\vec e`$, and all of whose bridges after $`e`$ are closed or have a bad endpoint. Different bridges have different endpoints, so by Lemma 1(a), and since the states of bridges are independent of $`\mathrm{Bad}`$, a given path of length $`n`$ has this property with probability at most $`(1-p+2\varepsilon)^n\le0.42^n`$. There are $`2^n`$ paths, so $`a(p)=0`$ and $`\Sigma=\varnothing`$. Hence $`p_u\le0.59`$.

*Lower bound.* Let $`1/3\le p\lt1/2`$. The Peierls bound in Lemma 1(a) with $`(2/3)^{2M}`$ in place of $`2^{-2M}`$ shows that for large $`M`$ every face contains an infinite open $`A`$-cluster. The closed bridges of a sheet $`P`$ form a percolation on the 3-regular tree $`T_P`$ with parameter $`1-p\gt1/2`$, so almost surely there is a two-sided infinite path $`\pi`$ of closed bridges in $`T_P`$. By the remark on cuts in Section 2, removing the bridges of $`\pi`$ separates the bushes of the left faces from the bushes of the right faces, and both kinds exist, so there are at least two infinite clusters. Since uniqueness at one parameter implies uniqueness at all larger ones (Häggström, Peres and Schonmann; Schonmann), $`p_u\ge1/2`$. $`\square`$

The theorem on $`p_u`$ will follow from:

**Proposition 5.** For large $`M`$: if $`1/2\le p\lt3/5`$ and $`G[p]`$ does not have a unique infinite cluster, then there is $`p'\gt p`$ such that $`G[p']`$ does not have a unique infinite cluster.

Indeed, if $`G[p_u]`$ did not have a unique infinite cluster, then Proposition 5 and Lemma 4(c) would give $`p_u\ge p'\gt p_u`$.

## 5. Upper bound for several barriers

Let $`r=1-p+\varepsilon`$. For a directed bridge $`\vec e=(L|R)`$ in the sheet $`P`$, let $`x_1,x_2,\dots`$ be the vertices of $`L\cap P`$ whose bridges are beyond $`\vec e`$, in order starting next to $`e`$, and let $`x_1',x_2',\dots`$ be the same for $`R`$. Define

```math
S(\vec e)=\sum_{k\ge1}r^{\,\#\{j\le k:\ x_j\text{ good}\}}+\sum_{k\ge1}r^{\,\#\{j\le k:\ x'_j\text{ good}\}} .
```

This random variable depends only on the $`A`$-edges in $`L`$ and $`R`$.

**Lemma 6.** Let $`\vec e_1,\dots,\vec e_m`$ be directed bridges, possibly in different sheets, with $`e_i=(L_i|R_i)`$. Suppose the sets $`\mathrm{Fresh}(\vec e_i)`$ are pairwise disjoint and contain none of the faces $`L_j,R_j`$. Let $`\mathcal A`$ be an event that depends only on edges with no endpoint in $`\bigcup_i\mathrm{Fresh}(\vec e_i)`$. Then

```math
P\Bigl(\mathcal A\cap\bigcap_{i=1}^mI(\vec e_i)\Bigr)\ \le\ a^m\,E\Bigl[\mathbf 1_{\mathcal A}\prod_{i=1}^mS(\vec e_i)\Bigr].
```

*Proof.* First consider one directed bridge $`\vec e=(L|R)`$, and suppose $`I(\vec e)`$ holds. Call a bridge $`(f|g)`$ beyond $`\vec e`$ *separating* if $`K_f`$ and $`K_g`$ are not joined in $`G_{\vec e}`$. Call $`e`$ separating as well. As in Lemma 4(a), a triangle beyond $`\vec e`$ that has one separating side has a second one. So there is an infinite path $`e,b_1,b_2,\dots`$ in $`T_P`$ of separating bridges beyond $`\vec e`$. The first triangle has corners $`L,R,g_1`$, so $`b_1`$ is $`(L|g_1)`$ or $`(R|g_1)`$. Suppose it is $`(L|g_1)`$. The path then follows the cusp $`L`$ for some number $`k`$ of steps, with $`b_j=(L|g_j)`$ for $`1\le j\le k`$, and then either $`k=\infty`$, or the next bridge is $`b_{k+1}=(g_k|g_{k+1})`$, the third side of the triangle $`L,g_k,g_{k+1}`$. All $`g_j`$ are fresh and distinct. In the second case let $`\vec b`$ be $`b_{k+1}`$ directed away from $`e`$. Then $`G_{\vec b}\subset G_{\vec e}`$, so $`I(\vec b)`$ holds. The bridge $`b_j`$ joins $`x_j\in L`$ to $`y_j=x_j\sigma\in g_j`$. It is separating, so it is closed, or $`x_j`$ is bad, or $`y_j`$ is bad.

Fix $`k`$ and fix the states of all edges with no endpoint in $`\mathrm{Fresh}(\vec e)`$. Let $`J`$ be the set of $`j\le k`$ with $`x_j`$ good. The conditional probability that $`I(\vec b)`$ holds and that for each $`j\in J`$ the bridge $`b_j`$ is closed or $`y_j`$ is bad is at most $`a\,r^{|J|}`$. To see this, note that $`G_{\vec b}`$ and all $`y_j`$ lie in $`\mathrm{Fresh}(\vec e)`$. The states of $`b_1,\dots,b_k`$, the $`A`$-edges in the faces $`g_1,\dots,g_{k-1}`$, and the edges of $`G_{\vec b}`$ (which contains the face $`g_k`$ and none of $`g_1,\dots,g_{k-1}`$) are independent of each other. Each $`j\in J`$ with $`j\lt k`$ contributes a factor at most $`(1-p)+\varepsilon=r`$ by Lemma 1(a). By Lemma 3 the event $`I(\vec b)`$ is stable, so $`P(I(\vec b),\,y_k\in\mathrm{Bad})\le\varepsilon a`$ by Lemma 2, and therefore $`I(\vec b)`$ together with the condition for $`j=k`$ has probability at most $`(1-p)a+\varepsilon a=ra`$.

If $`k=\infty`$ the same bound without $`\vec b`$ gives conditional probability at most $`r^{|\{j\le n:x_j\text{ good}\}|}`$ for every $`n`$. This tends to 0 as $`n\to\infty`$ almost surely, because by ergodicity infinitely many $`x_j`$ are good. Summing over $`k`$ and over the two choices $`L,R`$, the conditional probability of $`I(\vec e)`$ is at most $`a\,S(\vec e)`$.

For $`m`$ directed bridges fix the states of all edges with no endpoint in $`\bigcup_i\mathrm{Fresh}(\vec e_i)`$. This determines whether $`\mathcal A`$ holds, and determines all $`S(\vec e_i)`$. The events that were bounded for $`\vec e_i`$ depend on edges with an endpoint in $`\mathrm{Fresh}(\vec e_i)`$ and on fixed edges. An edge with endpoints in two different sets $`\mathrm{Fresh}(\vec e_i)`$, $`\mathrm{Fresh}(\vec e_j)`$ is not used by these events: the bridges $`b_l`$ have one endpoint in $`L_i\cup R_i`$, and the other edges used lie inside $`\mathrm{Fresh}(\vec e_i)`$. So the events are conditionally independent, and the bounds multiply. $`\square`$

**Lemma 7.** For large $`M`$ and $`1\le q\le6`$, $`E[S(\vec e)^q]^{1/q}\le2.2`$. Hence in the situation of Lemma 6 with $`m=3`$, $`P(\bigcap I(\vec e_i))\le11a^3`$.

*Proof.* We have $`0.4\le r\le0.51`$. For the first $`k`$ vertices $`x_1,\dots,x_k`$, Lemma 1(a) gives

```math
E\bigl[r^{-q\#\{j\le k:x_j\in\mathrm{Bad}\}}\bigr]=\sum_{X\subset\{x_1,\dots,x_k\}}(r^{-q}-1)^{|X|}P(X\subset\mathrm{Bad})\le(1+\varepsilon r^{-q})^k .
```

By Minkowski's inequality $`E[S^q]^{1/q}\le2\sum_{k\ge1}r^k(1+\varepsilon r^{-q})^{k/q}\le2\sum_{k\ge1}0.52^k\lt2.2`$ for large $`M`$. The second claim follows from Lemma 6 with $`\mathcal A`$ the sure event, Hölder's inequality and $`2.2^3\lt11`$. $`\square`$

## 6. Passing a face without touching its large cluster

Let $`x`$ be a vertex, $`f`$ its face, $`P`$ its sheet, and $`x_n=x\gamma^n`$. Let $`\mathrm{Cr}(x)`$ be the event that some cluster of percolation on the bush $`B^P_f`$ does not contain $`K_f`$ but contains $`x_n`$ and $`x_m`$ for some $`n\lt0\lt m`$. Its probability does not depend on $`x`$.

**Lemma 8.** For large $`M`$, $`P(\mathrm{Cr}(x))\le4\varepsilon`$.

*Proof.* Define truncated bushes by $`B^{P,0}_f=f`$, and let $`B^{P,d}_f`$ consist of $`f`$ and, for each sheet $`Q\ne P`$ that meets $`f`$, the bridges of $`Q`$ and the graphs $`B^{Q,d-1}_g`$ for $`g\in\mathcal F(Q)\setminus\{f\}`$. Let $`\mathrm{Cr}_d(x)`$ be the event defined like $`\mathrm{Cr}(x)`$ with $`B^{P,d}_f`$, and $`\chi_d`$ its probability. An open path from $`x_n`$ to $`x_m`$ in the bush lies in $`B^{P,d}_f`$ for all large $`d`$, and if it is not joined to $`K_f`$ in the bush then it is not joined to it in the truncated one. So $`P(\mathrm{Cr}(x))\le\liminf_d\chi_d`$, and it is enough to show $`\chi_d\le4\varepsilon`$ by induction on $`d`$.

Suppose $`\mathrm{Cr}_d(x)`$ holds with the cluster $`D`$, and take an open path in $`D`$ from $`x_n`$ to $`x_m`$. All vertices of $`D\cap f`$ are bad. The path consists of $`A`$-edges in $`f`$ and excursions outside $`f`$. An excursion leaves $`f`$ through a bridge at some vertex $`y_i`$ of a line $`\{y_l\}=f\cap Q`$, $`Q\ne P`$, with $`y_l=y_0\gamma^l`$, and comes back through the bridge at a vertex $`y_j`$ of the same line, since $`\mathbb T`$ is a tree. All vertices $`y_i,y_j`$ are in $`D\cap f`$, so they are bad. We may assume $`i\ne j`$, and if $`|i-j|=1`$ then $`y_i`$ and $`y_j`$ are joined by an $`A`$-edge of $`G`$ (open or closed). Let $`l`$ lie strictly between $`i`$ and $`j`$, and let $`g_l`$ be the face of $`y_l'=y_l\sigma`$. The Farey edge $`(f|g_l)`$ separates the cusps of $`Q`$ other than $`f,g_l`$ into two sides, with $`g_i`$ and $`g_j`$ on different sides, and no bridge of $`Q`$ joins the two sides. The excursion avoids $`f`$, so after its last visit to bushes on the side of $`g_i`$ it passes through $`B^{Q,d-1}_{g_l}`$, entering at $`y'_l\gamma^s`$ and leaving at $`y'_l\gamma^t`$ with $`s`$ and $`t`$ nonzero of opposite signs. If $`\mathrm{Cr}_{d-1}(y_l')`$ does not hold, then the cluster of this passage contains $`K_{g_l}`$, so $`K_{g_l}\subset D`$. If moreover $`y_l`$ and $`y_l'`$ were good and the bridge between them open, $`D`$ would contain $`K_f`$. So $`y_l`$ is *weak*, which means: $`y_l`$ is bad, or its bridge is closed, or $`y_l'`$ is bad, or $`\mathrm{Cr}_{d-1}(y_l')`$ holds. (For $`d=0`$ there are no excursions.)

This gives a sequence $`v_0=x_n,v_1,\dots,v_s=x_m`$ of bad vertices of $`f`$ in which consecutive ones are either joined by an $`A`$-edge of $`G`$, or have the form $`v_{i+1}=v_iz^{l}`$ with $`|l|\ge2`$ and all vertices $`v_iz^{l'}`$ with $`l'`$ strictly between $`0`$ and $`l`$ weak. Call these $`|l|-1`$ vertices the interior of the jump. Take such a sequence with $`s`$ as small as possible. Then the $`v_i`$ are distinct. No $`v_j`$ lies in the interior of a jump $`v_i\to v_{i+1}`$, and the interiors of two jumps are disjoint: otherwise a shorter sequence would exist, because bad vertices are weak, so inside a union of overlapping jump intervals one can go directly from an earlier $`v`$ to a later one.

Fix the sequence, and let $`Y`$ be the set of all interior vertices. The vertices $`y\in Y`$ have different bridges, the vertices $`y\sigma`$ are in different faces, and the truncated bushes attached to $`f`$ there are disjoint from each other and from $`f`$. So, expanding over the subset of $`Y`$ that is bad and using Lemma 1(a), the probability that all $`v_i`$ are bad and all $`y\in Y`$ are weak is at most $`\varepsilon^{s+1}r_d^{|Y|}`$ with $`r_d=\varepsilon+(1-p)+\varepsilon+\chi_{d-1}`$. By induction $`r_d\le0.6`$ for large $`M`$.

The $`z`$-coordinate changes by at most 1 along an $`A`$-edge and by $`|l|`$ in a jump, so $`s+|Y|\ge m-n`$. From a given vertex there are at most $`7M`$ possible $`A`$-edges and two jumps for each $`|l|\ge2`$. With $`\lambda=0.8`$, the sum over all sequences that start at $`x_n`$ and end at some $`x_m`$ with $`m\gt0`$ is therefore at most

```math
\varepsilon\,\lambda^{|n|+1}\sum_{s\ge1}\Bigl[\varepsilon\Bigl(\frac{7M}{\lambda}+\sum_{l\ge2}\frac{2\cdot0.6^{\,l-1}}{\lambda^{l}}\Bigr)\Bigr]^s\ \le\ \varepsilon\,\lambda^{|n|+1}
```

for large $`M`$. Summing over $`n\lt0`$ gives $`\chi_d\le\varepsilon\lambda^2/(1-\lambda)=3.2\,\varepsilon`$. The case $`d=0`$ is the same without jumps. $`\square`$

## 7. Lower bound for branch points

For a triangle $`t`$ let $`\beta`$ be the probability that all three sides of $`t`$ are in $`\Sigma`$.

**Lemma 9.** For large $`M`$, $`\beta\ge0.03\,a^3`$.

*Proof.* Let $`t`$ be in the sheet $`P`$ with corners $`f_1,f_2,f_3`$, and let $`\vec e_1,\vec e_2,\vec e_3`$ be its sides, directed away from $`t`$. Let $`\mathcal C`$ be the union of the events $`\mathrm{Cr}(x)`$ over the six endpoints $`x`$ of $`e_1,e_2,e_3`$. We claim that if $`I(\vec e_1),I(\vec e_2),I(\vec e_3)`$ hold, $`e_1,e_2,e_3`$ are closed and $`\mathcal C`$ does not hold, then $`K_{f_1},K_{f_2},K_{f_3}`$ are in three different clusters of $`G[p]`$.

Suppose not. Among all open paths that start in one of the three sets $`K_{f_i}`$ and end in another one, take one that uses the smallest number of bridges of $`P`$. It uses at least one, because different $`f_i`$ are in different bushes of $`P`$. Each bridge of $`P`$ other than $`e_1,e_2,e_3`$ is beyond exactly one $`\vec e_i`$. Suppose two consecutive bridges of $`P`$ on the path are beyond $`\vec e_i`$ and $`\vec e_j`$ with $`i\ne j`$. Between them the path passes through a bush $`B^P_h`$. Since $`h`$ is incident to bridges beyond both, $`h`$ is the common corner of $`e_i`$ and $`e_j`$. If $`x`$ and $`x\gamma`$ are the endpoints in $`h`$ of $`e_i`$ and $`e_j`$ (in one of the two orders), the path enters and leaves the bush at $`x\gamma^n`$ and $`x\gamma^m`$, one of $`n,m`$ negative and the other at least 2. As $`\mathrm{Cr}(x)`$ does not hold, this passage is joined to $`K_h`$ in the bush. So there are open paths from the starting set to $`K_h`$ and from $`K_h`$ to the final set, both with fewer bridges of $`P`$. At least one of them joins two different sets among $`K_{f_1},K_{f_2},K_{f_3}`$, which contradicts minimality. Hence all bridges of $`P`$ on the path are beyond one $`\vec e_i`$. The path begins in the bush of a corner of $`t`$ that is incident to a bridge beyond $`\vec e_i`$, so this corner is an endpoint face of $`e_i`$, and the same holds at the end. So the path lies in $`G_{\vec e_i}`$ and joins its two sets, contradicting $`I(\vec e_i)`$.

The events $`I(\vec e_i)`$ are decreasing, so by Harris' inequality $`P(\bigcap I(\vec e_i))\ge a^3`$. The event $`\mathcal C`$ depends only on the bushes $`B^P_{f_1},B^P_{f_2},B^P_{f_3}`$, which are disjoint from the sets $`\mathrm{Fresh}(\vec e_i)`$, and the hypotheses of Lemma 6 hold. By Lemma 6, the Cauchy–Schwarz inequality, Hölder's inequality, and Lemmas 7 and 8,

```math
P\Bigl(\mathcal C\cap\bigcap I(\vec e_i)\Bigr)\le a^3P(\mathcal C)^{1/2}E\Bigl[\prod S(\vec e_i)^2\Bigr]^{1/2}\le11\,(24\varepsilon)^{1/2}a^3 .
```

The states of $`e_1,e_2,e_3`$ are independent of all these events. So $`\beta\ge(1-p)^3\bigl(1-11(24\varepsilon)^{1/2}\bigr)a^3\ge0.4^3\cdot\tfrac12\,a^3\gt0.03\,a^3`$ for large $`M`$. $`\square`$

## 8. Dangerous blobs

Let $`W`$ be a finite connected set of vertices of $`G`$, and let $`\mathcal Q(W)`$ be the set of sheets that contain a vertex of $`W`$. There are at most $`|W|`$ of them. For $`Q\in\mathcal Q(W)`$ let $`E_Q`$ be the set of bridges that have an endpoint in $`\rho_Q(W)`$. It contains all bridges of $`Q`$ that touch $`W`$. By the Lipschitz property of $`\rho_Q`$ and because the bridges at $`y`$ and $`y\gamma`$ are sides of a common triangle, $`E_Q`$ is the edge set of a finite subtree of $`T_Q`$, with $`|E_Q|\le|W|`$. Let $`V_Q`$ be the set of the triangles in this subtree. The union of these triangles is an ideal polygon with $`|V_Q|+2\le|W|+3`$ corners. Its corners are faces and its sides are bridges, and the sides are exactly the bridges with one adjacent triangle in $`V_Q`$. We call the sides *exits* and direct them away from $`V_Q`$. The total number of exits over all $`Q\in\mathcal Q(W)`$ is at most $`|W|(|W|+3)\le4|W|^2`$.

**Lemma 10.** Any set of distinct exits of $`W`$ satisfies the hypotheses of Lemma 6.

*Proof.* Let $`\vec e`$ be an exit of $`V_Q`$. First, $`W\cap\mathrm{Fresh}(\vec e)=\varnothing`$. Indeed $`W`$ contains a vertex $`y`$ of $`Q`$, and the bridge at $`y`$ is in $`E_Q`$, so it is not beyond $`\vec e`$. Hence the face of $`y`$ is not fresh, and $`y\notin\mathrm{Fresh}(\vec e)`$. If $`W`$ met $`\mathrm{Fresh}(\vec e)`$, some edge of $`G`$ with both endpoints in $`W`$ would join $`\mathrm{Fresh}(\vec e)`$ to its complement. Such an edge is a bridge of $`Q`$ at a fresh face, so it is beyond $`\vec e`$. But it touches $`W`$ and so belongs to $`E_Q`$, a contradiction.

Exits of the same polygon have disjoint sets of fresh faces, none of which is a corner of the polygon, so the claim holds for them. Let $`\vec e,\vec e'`$ be exits of $`V_Q,V_{Q'}`$ with $`Q\ne Q'`$. Let $`k\in\mathcal F(Q)`$ be the first face on the path from $`Q`$ to $`Q'`$ in $`\mathbb T`$, and $`k'\in\mathcal F(Q')`$ the first face on the path from $`Q'`$ to $`Q`$. $`W`$ contains a vertex of $`Q'`$, which lies in $`B^Q_k`$. By the first part $`k`$ is not fresh for $`\vec e`$, and in the same way $`k'`$ is not fresh for $`\vec e'`$. If $`h`$ is a face in $`\mathrm{Fresh}(\vec e)`$, the path in $`\mathbb T`$ from $`Q`$ to $`h`$ begins with a face other than $`k`$. So the path from $`Q'`$ to $`h`$ goes through $`Q`$ and begins with $`k'`$. Hence $`h\notin\mathrm{Fresh}(\vec e')`$. The two faces $`L',R'`$ of $`e'`$ are in $`\mathcal F(Q')`$, so they lie in $`B^Q_k`$ (this includes the case that one of them is $`k`$), and so they are not in $`\mathrm{Fresh}(\vec e)`$. By symmetry the claim follows. $`\square`$

Call a blob $`W`$ *dangerous* if at least three of its exits are in $`\Sigma`$. (By Lemma 1(b) blobs are finite.)

**Lemma 11.** For large $`M`$ and every vertex $`x`$, the probability that $`x`$ lies in a dangerous blob is at most $`0.001\,a^3`$.

*Proof.* For three given exits $`e_1,e_2,e_3`$ of a finite connected set $`W\ni x`$, the event $`e_1,e_2,e_3\in\Sigma`$ is stable by Lemma 3. Its probability is at most $`11a^3`$ by Lemmas 10 and 7. By Lemma 2 the probability that in addition $`W`$ is a blob is at most $`11\,\theta^{|W|}a^3`$. There are at most $`(4|W|^2)^3`$ triples of exits, so the probability in question is at most $`a^3\sum_{n\ge1}(7eM)^n\,64n^6\cdot11\,\theta^n\le0.001a^3`$ for large $`M`$. $`\square`$

## 9. Proof of Proposition 5

Let $`1/2\le p\lt3/5`$ and suppose uniqueness fails at $`p`$. By Lemma 4(b), $`\Sigma\ne\varnothing`$ almost surely, so $`P(e\in\Sigma)\gt0`$ for each bridge $`e`$ (all bridges are equivalent under $`\Gamma`$), and hence $`a\gt0`$. Fix a sheet $`P`$. Let $`p\lt p'\lt3/5`$, and couple the configurations $`\omega\subset\omega'`$ at $`p`$ and $`p'`$ in the standard way. Good, bad, blobs, $`K_f`$ and $`\Sigma`$ always refer to $`\omega`$. For a bridge $`e`$ let $`W(e)`$ be the union of the blobs that contain an endpoint of $`e`$. Let $`\Sigma'`$ be the set of bridges $`e`$ of $`P`$ such that

* $`e\in\Sigma`$ and no endpoint of $`e`$ lies in a dangerous blob, and
* no edge in $`\{e\}\cup E(W(e))`$ belongs to $`\omega'\setminus\omega`$.

**Step 1: a barrier.** *If $`p'`$ is close enough to $`p`$, then with positive probability $`\Sigma'`$ contains a two-sided infinite path of $`T_P`$.* Consider $`\Sigma'`$ as a random forest in $`T_P`$ on the set $`V`$ of triangles that have a side in $`\Sigma`$. For a triangle $`t`$ of $`P`$, Lemma 4(a) and Lemma 9 give

```math
E\bigl[\deg_\Sigma(t);\,t\in V\bigr]=2P(t\in V)+\beta\ge2P(t\in V)+0.03a^3 .
```

By Lemma 11 the expected number of sides of $`t`$ with an endpoint in a dangerous blob is at most $`6\cdot0.001a^3`$. The probability that a given bridge $`e`$ violates the second condition tends to 0 as $`p'\downarrow p`$, because $`E(W(e))`$ is a finite set determined by $`\omega`$, and given $`\omega`$ each closed edge is in $`\omega'`$ with probability $`(p'-p)/(1-p)`$. So for $`p'`$ close to $`p`$ we get $`E[\deg_{\Sigma'}(t);\,t\in V]\gt2P(t\in V)`$.

The law of $`(V,\Sigma')`$ is invariant under the stabilizer of $`P`$ in $`\Gamma`$, a conjugate of $`\Lambda`$, which is a discrete group acting transitively on the vertices of $`T_P`$ with stabilizers of order 3. So the mass transport principle holds for it. If every component of $`\Sigma'`$ were finite or had exactly one end, the expected degree would be at most $`2P(t\in V)`$: a finite tree has average degree less than 2, and in a tree with one end let each vertex send mass 1 to its neighbour in the direction of the end, so that the degree of a vertex is 1 plus the mass it receives. (This is a standard fact, see Benjamini, Lyons, Peres and Schramm 1999, Theorem 7.2.) So with positive probability some component has at least two ends and contains a two-sided infinite path.

**Step 2: the barrier separates at $`p'`$.** *Let $`\pi\subset\Sigma'`$ be a two-sided infinite path of $`T_P`$. Then $`G[p']`$ has at least two infinite clusters.* Take the left and right faces of $`\mathcal F(P)`$ from the remark on cuts in Section 2. A bridge of $`P`$ joins a left face to a right face exactly when it belongs to $`\pi`$. Say that a vertex is left or right if it lies in the bush $`B^P_f`$ of a left or right face $`f`$. Then every edge of $`G`$ between a left and a right vertex is a bridge in $`\pi`$.

We show that no $`\omega'`$-open path joins a left good vertex to a right good vertex. This is enough, because then $`K_f`$ and $`K_g`$ for a left face $`f`$ and a right face $`g`$ are contained in different infinite clusters of $`\omega'`$. Suppose there is such a path. Looking at consecutive good vertices on it, we find a piece of it from a left good vertex $`y`$ to a right good vertex $`y'`$ whose inner vertices are all bad. The piece uses a bridge $`e=(L|R)\in\pi`$.

*No inner vertices.* Then $`e=\{y,y'\}`$ is open in $`\omega'`$, so it is open in $`\omega`$ by the second condition, and it joins $`K_L`$ to $`K_R`$ in $`\omega`$. This contradicts $`e\in\Sigma`$.

*Inner vertices.* They are consecutive neighbours in $`G`$, so they lie in one blob $`W`$. At least one endpoint of $`e`$ is an inner vertex, so $`W\subset W(e)`$, and by the second condition no edge that touches $`W`$ is in $`\omega'\setminus\omega`$. All edges of the piece touch $`W`$. So the piece is open in $`\omega`$, and $`y,y'`$ are in the same cluster of $`\omega`$. By the first condition $`W`$ is not dangerous. We use the polygons of Section 8. The bridge $`e`$ touches $`W`$, so it belongs to $`E_P`$, and $`L,R`$ are corners of the polygon $`V_P`$. Assign to each corner $`h`$ of a polygon the cluster of $`\omega`$ that contains $`K_h`$. An exit is in $`\Sigma`$ exactly when the clusters at its two ends are different. Going around a polygon, the number of exits in $`\Sigma`$ is therefore 0 if all clusters at the corners are equal, and at least 2 otherwise. The clusters at $`L`$ and $`R`$ differ. As $`W`$ is not dangerous, $`V_P`$ has exactly two exits in $`\Sigma`$, and for every other sheet $`Q\in\mathcal Q(W)`$ all corners of $`V_Q`$ have the same cluster.

Let $`k`$ be the face in $`\mathcal F(P)`$ whose bush contains $`y`$. *Then $`k`$ is a corner of $`V_P`$ and $`K_k`$ is in the same cluster of $`\omega`$ as $`y`$.* To see this, follow the piece from $`y`$ until it uses a bridge of $`P`$ for the first time. The faces it visits change only at bridges. Each of these bridges has an endpoint in $`W`$, so it belongs to a sheet $`Q\in\mathcal Q(W)`$ and to $`E_Q`$, and its two faces are corners of $`V_Q`$. If $`Q\ne P`$, the two faces have the same cluster. The path can leave $`B^P_k`$ only through a bridge of $`P`$ at the face $`k`$. So when it reaches the first bridge of $`P`$ it is in the face $`k`$, the cluster assigned to the current face has not changed, and it is the cluster of the good vertex $`y`$. This bridge is in $`E_P`$, so $`k`$ is a corner of $`V_P`$. In the same way, following the piece backwards from $`y'`$, the face $`k'\in\mathcal F(P)`$ whose bush contains $`y'`$ is a corner of $`V_P`$ and $`K_{k'}`$ is in the cluster of $`y'`$. So $`k`$ and $`k'`$ have the same cluster.

On the other hand $`k`$ is a left face and $`k'`$ a right face. So on the way around the polygon $`V_P`$ from $`k`$ to $`k'`$, on either side, there is an exit that belongs to $`\pi`$. As $`V_P`$ is a subtree of $`T_P`$, the path $`\pi`$ has at most two exits of $`V_P`$, so it has exactly two. These are in $`\Sigma`$, so they are the only two exits of $`V_P`$ in $`\Sigma`$. Removing them from the boundary of the polygon leaves two arcs, one with the left corners and one with the right corners. The cluster is constant along each arc and changes at the two exits. So $`k`$ and $`k'`$ have different clusters, a contradiction.

This proves Step 2. So with positive probability, and by ergodicity almost surely, $`G[p']`$ does not have a unique infinite cluster. This proves Proposition 5. $`\square`$

## 10. No invariant spanning tree

$`\Gamma`$ contains $`F_2\times\mathbb Z`$, so it is nonamenable. Suppose there were a random spanning tree of $`G`$ whose law is invariant under $`\Gamma`$. Together with an independent Bernoulli process to make the action free, it gives a probability measure preserving, essentially free action of $`\Gamma`$ whose orbit equivalence relation is treeable. The orbit relation of the subgroup $`F_2\times\mathbb Z`$ is a subrelation, so it is treeable too (Gaboriau 2000; Jackson, Kechris and Louveau 2002). Every essentially free action of $`F_2\times\mathbb Z`$ has cost 1, and a treeing realizes the cost (Gaboriau 2000). So the treeing would have average degree 2, and its trees would have at most two ends almost surely. Then the relation is hyperfinite and $`F_2\times\mathbb Z`$ is amenable (Adams 1990; Jackson, Kechris and Louveau 2002), which is false. (That nonamenable products with an infinite factor on each side have no invariant random spanning tree is due to Pemantle and Peres 2000.)

The FMSF of $`G`$ with independent uniform labels is an invariant random spanning forest. The event that it is connected is invariant, so by ergodicity it has probability 0 or 1, and probability 1 is impossible. So the FMSF is almost surely disconnected. By Lemma 4(d), Lemma 4(c) and Proposition 5, $`1/2\le p_u(G)\lt3/5`$ and $`G[p_u]`$ has a unique infinite cluster almost surely. This proves the theorem. $`\square`$

## 11. Remarks

1. Question 11.31 in the book of Lyons and Peres asks, for Cayley graphs with $`p_u\lt1`$, whether there is any implication between (i) more than one infinite cluster at $`p_u`$ and (ii) the absence of an invariant random spanning tree. The graph $`G`$ has (ii) and not (i), so (ii) does not imply (i). Whether (i) implies (ii) is not treated here.
2. Hutchcroft and Pan (arXiv:2409.12283, Remark 1.20) gave a counterexample to the original wording with $`p_u=1`$, a free product of a group without invariant spanning trees and $`\mathbb Z/2`$. They wrote that the conjecture remains open for groups with $`p_u\lt1`$, which is the case treated here.
3. The two stronger versions stated after Conjecture 11.18 (equality of the number of trees and the number of infinite clusters at $`p_u`$, and the matching between them) fail for $`G`$ as well.

## References

* S. Adams, *Trees and amenable equivalence relations*, Ergodic Theory Dynam. Systems 10 (1990), 1–14.
* I. Benjamini, R. Lyons, Y. Peres, O. Schramm, *Group-invariant percolation on graphs*, Geom. Funct. Anal. 9 (1999), 29–66.
* R. M. Burton, M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys. 121 (1989), 501–505.
* D. Gaboriau, *Coût des relations d'équivalence et des groupes*, Invent. Math. 139 (2000), 41–98.
* O. Häggström, Y. Peres, R. H. Schonmann, *Percolation on transitive graphs as a coalescent process: relentless merging followed by simultaneous uniqueness*, in: Perplexing Problems in Probability, Birkhäuser, 1999, 69–90.
* T. Hutchcroft, M. Pan, *Percolation at the uniqueness threshold via subgroup relativization*, https://arxiv.org/abs/2409.12283
* S. Jackson, A. S. Kechris, A. Louveau, *Countable Borel equivalence relations*, J. Math. Log. 2 (2002), 1–80.
* T. M. Liggett, R. H. Schonmann, A. M. Stacey, *Domination by product measures*, Ann. Probab. 25 (1997), 71–95.
* R. Lyons, Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016, and the online edition, https://rdlyons.pages.iu.edu/prbtree/
* R. Lyons, Y. Peres, O. Schramm, *Minimal spanning forests*, Ann. Probab. 34 (2006), 1665–1692, https://arxiv.org/abs/math/0412263
* R. Lyons, O. Schramm, *Indistinguishability of percolation clusters*, Ann. Probab. 27 (1999), 1809–1836.
* R. Pemantle, Y. Peres, *Nonamenable products are not treeable*, Israel J. Math. 118 (2000), 147–155.
* R. H. Schonmann, *Stability of infinite clusters in supercritical percolation*, Probab. Theory Related Fields 113 (1999), 287–300.
