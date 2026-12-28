# Universal families for pants decompositions grow superpolynomially

## 1. Statements

Let $`S`$ be the closed orientable surface of genus $`g\ge2`$. Curves are simple, closed and essential, and they are considered up to isotopy. A *pants decomposition* is a set of $`3g-3`$ pairwise disjoint, pairwise non-isotopic curves. It cuts $`S`$ into $`2g-2`$ pairs of pants. Its *type* is its class under homeomorphisms of $`S`$. A finite set $`\Gamma`$ of curves is a *universal family for pants decompositions* if every type is the type of some pants decomposition $`P\subseteq\Gamma`$. If other closed curves are admitted in $`\Gamma`$, they can be discarded, because a pants decomposition contains none. All logarithms are natural.

**Theorem 1.** There is an absolute constant $`c>0`$ such that for every $`g\ge2`$ every universal family $`\Gamma`$ for pants decompositions of the closed orientable surface of genus $`g`$ satisfies

```math
|\Gamma|\ \ge\ \exp\bigl(c(\log g)^2\bigr).
```

So $`|\Gamma|`$ grows faster than every polynomial in $`g`$. This answers Question 4 of Bin, Fuladi, de Mesmay and Tinarrage [BFMT] in the affirmative. Their bounds are $`\Omega(g^2/\log^2g)`$ from below and $`2^{O(\sqrt{g\log g})}`$ from above.

**Theorem 2.** For every $`\delta>0`$ there are $`c_\delta>0`$ and $`g_\delta`$ such that for $`g\ge g_\delta`$ every set $`\Gamma`$ of curves that realizes at least $`g^{\delta g}`$ types of pants decompositions satisfies $`|\Gamma|\ge\exp\bigl(c_\delta(\log g)^2/\log\log g\bigr)`$.

There are $`g^{g}e^{O(g)}`$ types in total [B], so a family of polynomial size realizes only $`g^{o(g)}`$ of them.

*Idea.* Let $`P\subseteq\Gamma`$ be a pants decomposition and let $`U\subseteq P`$ be a random subset that contains each curve with probability $`\varepsilon`$. A fixed system of $`6g-3`$ disjoint loops with a common base point is cut by $`U`$ into arcs. However complicated $`P`$ is with respect to the loops, these arcs fall into at most $`6g-3`$ homotopy classes. A sampling argument of Clarkson and Shor then shows that a typical class crosses only about $`1/\varepsilon`$ different curves of $`P`$. The type of $`P`$ can be rebuilt from $`U`$ and from the small subgraphs of the dual graph which these arcs visit. So a type is encoded by about $`\varepsilon g`$ elements of $`\Gamma`$ and $`O(g/\varepsilon)`$ further bits. As there are $`g^{g}e^{O(g)}`$ types, the choice $`\varepsilon\approx1/\log g`$ gives Theorem 1.

## 2. Set-up

Put $`n=2g-2`$ and $`m=3g-3=\tfrac32n`$. Let $`\Gamma`$ be a finite set of pairwise non-isotopic curves and let $`N=|\Gamma|`$.

Fix a hyperbolic metric on $`S`$ and represent each member of $`\Gamma`$ by its closed geodesic. Members that can be isotoped apart are then disjoint. Choose a point $`p\in S`$ on none of these geodesics and put $`S^\circ=S\setminus\{p\}`$. A curve of $`\Gamma`$ is essential in $`S`$, so in $`S^\circ`$ it bounds neither a disc nor a once-punctured disc. Curves that are not isotopic in $`S`$ are not isotopic in $`S^\circ`$. Now fix a complete hyperbolic metric of finite area on $`S^\circ`$, so that $`p`$ becomes a cusp, and replace every member of $`\Gamma`$ by its closed geodesic in $`S^\circ`$. Disjoint members stay disjoint. A pants decomposition $`P\subseteq\Gamma`$ is moved by an isotopy of $`S^\circ`$, so it keeps its type in $`S`$. From now on the members of $`\Gamma`$ are these geodesics of $`S^\circ`$.

Fix also an ideal triangulation of $`S^\circ`$ by complete simple geodesics $`x_1,\dots,x_M`$, where $`M=-3\chi(S^\circ)=6g-3`$. The $`x_i`$ are pairwise disjoint and both ends of each run into the cusp. After $`p`$ is put back they form a triangulation of $`S`$ with the single vertex $`p`$, so the loops $`x_i`$ generate $`\pi_1(S,p)`$. Fix an orientation of $`S`$, of every $`x_i`$ and of every member of $`\Gamma`$. All these choices depend on $`\Gamma`$ only.

Let $`P\subseteq\Gamma`$ be a pants decomposition. Its *dual graph* $`G`$ has the $`n`$ components of $`S\setminus\bigcup P`$ as vertices and the members of $`P`$ as edges, an edge joining the components on the two sides of the curve. It is a connected cubic multigraph, loops allowed. The type of $`P`$ is determined by the isomorphism class of $`G`$, and every connected cubic multigraph on $`n`$ vertices occurs. Let $`v_0`$ be the vertex whose component contains $`p`$. Every $`x_i`$ crosses $`\bigcup P`$ transversally in finitely many points, because closed geodesics stay out of a neighbourhood of the cusp.

A path in $`S`$ that is transverse to $`\bigcup P`$ gives a path in $`G`$: write down the components and the curves in the order in which they are met.

## 3. Arcs

For $`U\subseteq P`$ the *$`U`$-arcs* are the pieces into which the points of $`x_i\cap\bigcup U`$ cut the geodesics $`x_i`$, for $`i=1,\dots,M`$. Each end of a $`U`$-arc lies on a side of a curve of $`U`$ or runs into the cusp. Homotopies of arcs in $`S^\circ\setminus\bigcup U`$ may slide the ends along the sides of the curves of $`U`$, and they keep ends in the cusp there. We do not distinguish an arc from its reverse.

**Lemma 1.** For every $`U\subseteq P`$ the $`U`$-arcs form at most $`6g-3`$ homotopy classes in $`S^\circ\setminus\bigcup U`$.

*Proof.* Let $`Y`$ be a component of $`S^\circ\setminus\bigcup U`$, completed by its boundary geodesics. A lift of a $`U`$-arc in $`Y`$ to the universal cover is a geodesic arc. It cannot have both ends on one lift of a boundary geodesic or at one ideal point, so the $`U`$-arcs in $`Y`$ are essential. They are pairwise disjoint. Shrink every boundary curve of $`Y`$ to a puncture. The arcs become pairwise disjoint essential arcs between punctures, and arcs from different classes stay non-homotopic. Such a system extends to an ideal triangulation, so there are at most $`-3\chi(Y)`$ classes in $`Y`$. The sum over all $`Y`$ is $`-3\chi(S^\circ)=6g-3`$. $`\square`$

A *segment* is a subarc $`\tau`$ of some $`x_i`$ such that each end of $`\tau`$ is a point of $`x_i\cap\bigcup P`$ or an end of $`x_i`$. Let $`\partial\tau\subseteq P`$ be the set of the curves that contain an end point of $`\tau`$, so $`|\partial\tau|\le2`$. Let $`K(\tau)\subseteq P`$ be the set of the curves that cross the interior of $`\tau`$. Call $`\tau`$ *clean* if $`K(\tau)\cap\partial\tau=\varnothing`$. By definition

```math
\tau\text{ is a }U\text{-arc}\iff\partial\tau\subseteq U\ \text{ and }\ K(\tau)\cap U=\varnothing ,
\tag{1}
```

and then $`\tau`$ is clean. Two clean segments $`\tau,\tau'`$ are *equivalent* if $`\partial\tau=\partial\tau'`$ and $`\tau,\tau'`$ are homotopic in $`S^\circ\setminus\bigcup\partial\tau`$. This relation does not involve $`U`$.

**Lemma 2.** Let $`\tau,\tau'`$ be equivalent clean segments.

1. After reversing $`\tau'`$ if necessary, $`\tau`$ and $`\tau'`$ start on the same side of the same curve, or both in the cusp, and give the same path in $`G`$. The same is true for their ends. In particular $`K(\tau)=K(\tau')`$.
2. If $`\tau`$ is a $`U`$-arc, then $`\tau'`$ is a $`U`$-arc.
3. Two $`U`$-arcs are equivalent if and only if they are homotopic in $`S^\circ\setminus\bigcup U`$.

*Proof.* Let $`Y`$ be the component of $`S^\circ\setminus\bigcup\partial\tau`$ that contains $`\tau`$ and let $`\widetilde Y`$ be its universal cover, a convex region of the hyperbolic plane bounded by lifts of curves of $`\partial\tau`$. As $`\tau`$ and $`\tau'`$ are homotopic, they have lifts $`\widetilde\tau,\widetilde\tau'`$ that join the same $`L_1`$ to the same $`L_2`$, where each $`L_j`$ is a boundary geodesic of $`\widetilde Y`$ or an ideal point over the cusp. This gives the statement on starts and ends in part 1. The curves of $`P\setminus\partial\tau`$ are disjoint from those of $`\partial\tau`$. So their lifts to $`\widetilde Y`$ are pairwise disjoint complete geodesics which are disjoint from the boundary and which have no end point over the cusp. A geodesic arc in $`\widetilde Y`$ from $`L_1`$ to $`L_2`$ crosses such a lift $`\beta`$ exactly once if $`\beta`$ separates $`L_1`$ from $`L_2`$, and not at all otherwise. The lifts that separate $`L_1`$ from $`L_2`$ are linearly ordered, and the arc crosses them in this order. Hence $`\widetilde\tau`$ and $`\widetilde\tau'`$ cross the same lifts in the same order and in the same direction. This proves part 1. Part 2 follows from part 1 and (1).

For part 3 let $`\tau,\tau'`$ be $`U`$-arcs. If they are homotopic in $`S^\circ\setminus\bigcup U`$, then their ends lie on the same curves, so $`\partial\tau=\partial\tau'`$, and they are homotopic in the larger surface $`S^\circ\setminus\bigcup\partial\tau`$. Conversely, let them be equivalent and take $`\widetilde\tau,\widetilde\tau'`$ as above. The arcs $`\widetilde\tau,\widetilde\tau'`$ and the parts of $`L_1,L_2`$ between their ends bound a region $`Q`$, possibly pinched. A lift of a curve of $`U\setminus\partial\tau`$ crosses none of $`\widetilde\tau,\widetilde\tau',L_1,L_2`$, and it is a complete geodesic without end points over the cusp, so it cannot lie in $`Q`$. Hence $`Q`$ contains no point over $`\bigcup U`$ in its interior, and pushing $`\widetilde\tau`$ to $`\widetilde\tau'`$ through $`Q`$ gives a homotopy in $`S^\circ\setminus\bigcup U`$. $`\square`$

Let $`\mathcal C`$ be the finite set of equivalence classes of clean segments. By Lemma 2 the sets $`\partial c`$ and $`K(c)`$ are defined for $`c\in\mathcal C`$. Put $`k(c)=|K(c)|`$. For $`U\subseteq P`$ let

```math
\mathcal C(U)=\{c\in\mathcal C:\ \partial c\subseteq U,\ K(c)\cap U=\varnothing\}.
```

By (1) and Lemma 2 the elements of $`\mathcal C(U)`$ correspond to the homotopy classes of $`U`$-arcs, so Lemma 1 gives

```math
|\mathcal C(U)|\le 6g-3\qquad\text{for every }U\subseteq P.
\tag{2}
```

**Lemma 3.** Let $`0\lt\varepsilon\le1`$ and let $`U`$ contain each curve of $`P`$ independently with probability $`\varepsilon`$. Let $`f:\{0,1,2,\dots\}\to[0,\infty)`$ be a function. Then

```math
\mathbb E\sum_{c\in\mathcal C(U)}f(k(c))\ \le\ 4(6g-3)\,\sup_{k\ge0}\,e^{-\varepsilon k/2}f(k).
```

*Proof.* This is the argument of Clarkson and Shor [CS]. For $`0\lt q\le1`$ let $`U_q`$ contain each curve independently with probability $`q`$. Since $`\partial c`$ and $`K(c)`$ are disjoint,

```math
\Pr[c\in\mathcal C(U_q)]=q^{|\partial c|}(1-q)^{k(c)} .
```

By (2), $`\sum_cq^{|\partial c|}(1-q)^{k(c)}\le6g-3`$ for every $`q`$. We use this for $`q=\varepsilon/2`$. As $`|\partial c|\le2`$ and $`(1-\varepsilon)/(1-\varepsilon/2)\le1-\varepsilon/2\le e^{-\varepsilon/2}`$,

```math
\varepsilon^{|\partial c|}(1-\varepsilon)^{k(c)}\le4e^{-\varepsilon k(c)/2}\,(\varepsilon/2)^{|\partial c|}(1-\varepsilon/2)^{k(c)} .
```

Multiply by $`f(k(c))`$ and sum over $`c`$. $`\square`$

With $`f(k)=k`$ the supremum is at most $`2/(e\varepsilon)`$, so

```math
\mathbb E\sum_{c\in\mathcal C(U)}k(c)\le\frac{18g}{\varepsilon}.
\tag{3}
```

With $`f(k)=1`$ for $`k\ge k_0`$ and $`f(k)=0`$ otherwise,

```math
\mathbb E\,|\{c\in\mathcal C(U):k(c)\ge k_0\}|\le24g\,e^{-\varepsilon k_0/2}.
\tag{4}
```

## 4. Reconstruction

Every edge of a graph consists of two half-edges, one at each of its ends. For $`\gamma\in P`$ call them the left and the right half-edge of $`\gamma`$, according to the sides of the oriented curve. At every vertex of $`G`$ label the three half-edges by $`1,2,3`$ in some way.

Let $`U\subseteq P`$. From each class $`c\in\mathcal C(U)`$ select the $`U`$-arc on the $`x_i`$ with the least index $`i`$, the first one along $`x_i`$ if there are several, directed as $`x_i`$. It gives a path in $`G`$ from a vertex $`s_c`$ to a vertex $`t_c`$. Let $`D_c\subseteq G`$ be the subgraph of the vertices and edges on this path. It is connected and has exactly the $`k(c)`$ edges $`K(c)`$. The *record* of $`c`$ is the isomorphism class of $`D_c`$ with the labels of its half-edges and with the marked vertices $`s_c,t_c`$.

**Lemma 4.** The isomorphism class of $`G`$ is determined by the set $`U\subseteq\Gamma`$, the labels of the two half-edges of every $`u\in U`$, and the records of all $`c\in\mathcal C(U)`$.

*Proof.* The set $`U`$ alone determines all $`U`$-arcs, their homotopy classes, the selected arcs, and for each selected arc the side of a curve of $`U`$, or the cusp, where it starts and where it ends. So the following graph $`H`$ is determined by the data. Take a vertex $`q`$. For each $`u\in U`$ take an edge with two new end vertices $`u^{\mathrm l},u^{\mathrm r}`$, and give its half-edges the labels of the half-edges of $`u`$. For each $`c\in\mathcal C(U)`$ take a copy of $`D_c`$. Identify the vertex $`s_c`$ of this copy with $`u^{\mathrm l}`$ or $`u^{\mathrm r}`$ if the selected arc starts on the left or right side of $`u`$, and with $`q`$ if it starts in the cusp. Do the same with $`t_c`$ and the end of the arc.

There is a label-preserving graph map $`\varphi:H\to G`$. It sends $`q`$ to $`v_0`$, the edge of $`u`$ to $`u`$, and each copy of $`D_c`$ to $`D_c`$ by the inclusion. The identifications are respected, since an arc that starts on a side of $`u`$ starts in the component on this side. Let $`H_0`$ be the component of $`H`$ that contains $`q`$.

*The map $`\varphi_*:\pi_1(H_0,q)\to\pi_1(G,v_0)`$ is onto.* Collapsing pants to vertices and annular neighbourhoods of the curves to edges gives a map $`\rho:S\to G`$ with $`\rho(p)=v_0`$. It has a right inverse up to homotopy, so it is onto on fundamental groups. The images of the loops $`x_i`$ therefore generate $`\pi_1(G,v_0)`$. The path of $`x_i`$ in $`G`$ is a concatenation of paths of $`U`$-arcs and of edges of $`U`$. By Lemma 2 the path of a $`U`$-arc of class $`c`$ is that of the selected arc or its reverse, so it lifts to the copy of $`D_c`$ in $`H`$ and connects the correct identified vertices. Hence the path of $`x_i`$ lifts to a closed path in $`H`$ from $`q`$ to $`q`$.

*Folding* [S]. Let $`\sim`$ be the smallest equivalence relation on the vertices and half-edges of $`H_0`$ with these properties: half-edges with the same label at equivalent vertices are equivalent, the opposites of equivalent half-edges are equivalent, and equivalent half-edges are attached to equivalent vertices. In $`G`$ only equal half-edges have the same label and the same vertex, so $`\varphi`$ is constant on equivalence classes. In particular the two halves of one edge are not equivalent. Therefore $`F=H_0/{\sim}`$ is a graph, $`\varphi`$ induces a map $`\psi:F\to G`$, the map $`\psi_*`$ is onto on fundamental groups, and $`\psi`$ is injective on the half-edges at each vertex.

*The map $`\psi`$ is an isomorphism.* Suppose $`\psi(y_1)=\psi(y_2)=z`$ for two different vertices $`y_1,y_2`$ of $`F`$. Let $`a`$ be a path without backtracking from $`y_1`$ to $`y_2`$. Since $`\psi`$ is locally injective, $`\psi(a)`$ is a closed path at $`z`$ without backtracking. As $`\psi_*`$ is onto, there is a closed path $`b`$ at $`y_1`$ without backtracking such that $`\psi(b)`$ is homotopic to $`\psi(a)`$. A homotopy class contains only one path without backtracking, so $`\psi(b)=\psi(a)`$. Both $`a`$ and $`b`$ start at $`y_1`$ and $`\psi`$ is locally injective, so $`a=b`$, which contradicts $`y_1\ne y_2`$. Hence $`\psi`$ is injective on vertices, and then also on half-edges. Let $`F'=\psi(F)`$ and suppose that an edge $`e`$ of $`G`$ is not in $`F'`$. If $`G\setminus e`$ is connected, then some closed path at $`v_0`$ runs through $`e`$ exactly once. If $`G\setminus e`$ is disconnected, let $`Z`$ be the component that does not meet the connected graph $`F'`$. One vertex of $`Z`$ has degree $`2`$ in $`Z`$ and all others have degree $`3`$, so $`Z`$ contains a cycle. In both cases there is a class in $`H_1(G;\mathbb Z/2)`$ which involves an edge outside $`F'`$, so it is not in the image of $`H_1(F';\mathbb Z/2)`$. This contradicts surjectivity. So $`F'=G`$.

Thus $`G\cong F`$, and $`F`$ is determined by $`H`$. $`\square`$

## 5. Many types without dense small subgraphs

The *cycle rank* of a connected graph with $`r`$ vertices and $`s`$ edges is $`s-r+1`$.

**Lemma 5.** There are absolute constants $`A,C_1\ge1`$ such that for all sufficiently large even $`n`$ there are at least $`n^{n/2}e^{-C_1n}`$ isomorphism classes of connected cubic multigraphs $`G`$ on $`n`$ vertices with the following property.

(∗) Every connected subgraph of $`G`$ with $`r\le\sqrt n`$ vertices has cycle rank at most $`4+Ar/\log n`$.

*Proof.* Give each of $`n`$ vertices three labelled half-edges and take a uniformly random perfect matching of the $`3n`$ half-edges. There are $`(3n-1)!!=(3n)!/(2^{3n/2}(3n/2)!)\ge(3n/e)^{3n/2}`$ matchings for large $`n`$. An isomorphism class arises from at most $`n!\,6^n`$ of them. So it is enough to show that the random multigraph is connected and satisfies (∗) with probability at least $`1/2`$ for large $`n`$.

*Connectedness.* If the multigraph is disconnected, there is a set of $`r\le n/2`$ vertices whose half-edges are matched among themselves, and $`r`$ is even. The expected number of such sets is

```math
\sum_r\binom nr\frac{(3r-1)!!\,(3n-3r-1)!!}{(3n-1)!!}
=\sum_r\binom nr\binom{3n/2}{3r/2}\binom{3n}{3r}^{-1}
\le\sum_r\binom nr\binom{3n/2}{3r/2}^{-1}
\le\sum_r\binom{n/2}{r/2}^{-1}.
```

Here we used $`\binom{2a}{2b}\ge\binom ab^2`$ and $`\binom{n+n/2}{r+r/2}\ge\binom nr\binom{n/2}{r/2}`$. The term $`r=2`$ is $`2/n`$, and the other at most $`n/4`$ terms are at most $`\binom{n/2}2^{-1}`$ each. The sum tends to $`0`$.

*Property (∗).* Let $`r\le\sqrt n`$ and $`r\le s\le3r/2`$. A set of $`s`$ given disjoint pairs of half-edges is contained in the matching with probability $`\prod_{i=0}^{s-1}(3n-1-2i)^{-1}\le n^{-s}`$. A set of $`r`$ vertices has fewer than $`9r^2/2`$ pairs of half-edges. So the expected number of subgraphs with $`r`$ vertices and $`s`$ edges is at most

```math
\binom nr\binom{\lfloor9r^2/2\rfloor}{s}n^{-s}
\le\Bigl(\frac{en}{r}\Bigr)^r\Bigl(\frac{9er}{2}\Bigr)^sn^{-s}
\le B^r\Bigl(\frac rn\Bigr)^{s-r}\le B^rn^{-(s-r)/2},
\qquad B=e(9e/2)^{3/2}.
```

Put $`A=2\log B`$. For cycle rank $`\varrho=s-r+1>4+Ar/\log n`$ we have $`n^{-(s-r)/2}=n^{-(\varrho-1)/2}\lt n^{-3/2}B^{-r}`$. The sum over these $`\varrho`$ is geometric with ratio $`n^{-1/2}`$, so for each $`r`$ it is at most $`2n^{-3/2}`$ after multiplication by $`B^r`$. The sum over $`r\le\sqrt n`$ is at most $`2/n`$. $`\square`$

**Lemma 6.** There is an absolute constant $`A_1`$ such that for all sufficiently large $`n`$, every $`k\le\sqrt n-1`$ and all graphs $`G`$ with property (∗), at most $`A_1^{k+1}`$ different records with $`k`$ edges occur.

*Proof.* Let $`D`$ be the graph of such a record, $`r\le k+1`$ its number of vertices and $`\varrho`$ its cycle rank. Search $`D`$ depth first from $`s_c`$ and visit half-edges in the order of their labels. The spanning tree that is found, with its labels, is described by a sequence of $`2(r-1)`$ steps. Each step returns to the parent or moves to a new vertex along half-edges with given labels, so there are at most $`10`$ choices per step. The remaining $`\varrho`$ edges are pairs of half-edges at the $`r`$ vertices, which gives at most $`(3k+3)^{2\varrho}`$ choices. There are at most $`k+1`$ choices for $`t_c`$. By (∗), $`\varrho\le4+A(k+1)/\log n=:\varrho_0`$. Summing over $`r\le k+1`$ we get at most $`2\cdot100^k(3k+3)^{2\varrho_0+1}`$ records. Here $`2\varrho_0+1=9+2A(k+1)/\log n`$, and $`3k+3\le3\sqrt n\le n`$ for $`n\ge9`$. So $`(3k+3)^{2\varrho_0+1}\le(3k+3)^9e^{2A(k+1)}`$, and the claim follows. $`\square`$

## 6. Proof of Theorem 1

Let $`\Gamma`$ be a universal family. Let $`n`$ be large and $`(\log n)^{-1}\le\varepsilon\le1`$. For every isomorphism class $`G`$ from Lemma 5 fix a pants decomposition $`P_G\subseteq\Gamma`$ with dual graph $`G`$. Choose $`U\subseteq P_G`$ at random as in Lemma 3. Markov's inequality, $`\mathbb E|U|=\varepsilon m`$, (3) and (4) show that with positive probability

```math
|U|\le3\varepsilon m,\qquad\sum_{c\in\mathcal C(U)}k(c)\le\frac{54g}\varepsilon,\qquad k(c)\lt\sqrt n-1\ \text{ for all }c\in\mathcal C(U).
```

The first two conditions fail with probability at most $`1/3`$ each. The third fails with probability at most $`24g\,e^{-\varepsilon(\sqrt n-1)/2}`$, which tends to $`0`$. Fix such a set $`U_G`$.

By Lemma 4 the class $`G`$ is determined by $`U_G`$, the labels of the half-edges of its members, and the records. We count the possible data.

* There are at most $`(N+1)^{3\varepsilon m}`$ sets $`U_G`$ and at most $`9^{m}`$ labellings.
* The set $`U_G`$ determines $`\mathcal C(U_G)`$ as a set of at most $`6g-3`$ homotopy classes. The numbers $`k(c)`$ have sum at most $`54g/\varepsilon`$, so there are at most $`2^{54g/\varepsilon+6g}`$ possibilities for them. Given these numbers, Lemma 6 leaves at most $`A_1^{54g/\varepsilon+6g}`$ possibilities for the records.

So there is an absolute constant $`C_2\ge1`$ such that

```math
\frac n2\log n-C_1n\ \le\ 3\varepsilon m\log(N+1)+\frac{C_2n}{\varepsilon}.
```

Put $`\varepsilon=4C_2/\log n`$. The last term is $`\frac14n\log n`$. For large $`n`$ we get $`\frac18n\log n\le\frac{9}{2}\varepsilon n\log(N+1)`$, that is

```math
\log(N+1)\ge\frac{(\log n)^2}{144\,C_2}.
```

As $`n=2g-2\ge g`$, this proves the theorem for large $`g`$. For the remaining $`g`$ we have $`N\ge3g-3\ge3`$, so a smaller constant $`c`$ covers them. $`\square`$

## 7. Proof of Theorem 2

Use the same encoding without Lemma 5. A subgraph of a cubic graph with $`k`$ edges and $`r`$ vertices satisfies $`k\le3r/2`$, so its cycle rank is at most $`k/3+1`$, and the count in the proof of Lemma 6 gives at most $`\exp(C_3(k+1)\log(k+2))`$ records with $`k`$ edges. Lemma 3 with $`f(k)=(k+1)\log(k+2)`$ gives

```math
\mathbb E\sum_{c\in\mathcal C(U)}(k(c)+1)\log(k(c)+2)\le C_4\,g\,\varepsilon^{-1}\log(2/\varepsilon).
```

For each realized type choose $`U`$ such that $`|U|\le3\varepsilon m`$ and this sum is at most three times its mean bound. Encoding as before we obtain, for a set of at least $`g^{\delta g}`$ types,

```math
\delta g\log g\le3\varepsilon m\log(N+1)+C_5\,g\,\varepsilon^{-1}\log(2/\varepsilon).
```

Let $`\varepsilon=C\log\log g/\log g`$ with $`C=C(\delta)`$ large. For large $`g`$ the last term is at most $`(2C_5/C)\,g\log g\le\frac12\delta g\log g`$. So $`\log(N+1)\ge\delta\log g/(18\varepsilon)`$, which is the claim. $`\square`$

## 8. Two consequences

**Universal shortest-path metrics.** A Riemannian metric on $`S`$ is *$`k`$-universal* if every graph that embeds in $`S`$ has an embedding whose edges are concatenations of $`k`$ shortest paths. Bin, Fuladi, de Mesmay and Tinarrage proved that for fixed $`k`$ no such metric exists if $`g`$ is large [BFMT, Theorem 3]. They note that this would also follow from a positive answer to their Question 4. Theorem 1 supplies it: a $`k`$-universal metric yields a universal family in which any two curves cross at most $`16k^2`$ times [BFMT, Lemma 9], and by Greene [G, Theorem 3] such a family has $`O_k(g^{16k^2+1}\log g)`$ members.

**Lengths.** There are an absolute constant $`c'>0`$ and $`g_0`$ with the following property. If $`X`$ is a closed hyperbolic surface of genus $`g\ge g_0`$, then there is a type of pants decomposition such that every realization of this type by closed geodesics of $`X`$ contains a curve of length at least $`c'(\log g)^2`$. Indeed, if every type has a realization with all lengths at most $`L`$, then the simple closed geodesics of length at most $`L`$ form a universal family. At most $`3g-3`$ of them have length at most $`2\mathop{\mathrm{arsinh}}1`$, and there are at most $`(g-1)e^{L+6}`$ others [Bu, Lemma 6.6.4].

## 9. Remarks

The constants are not optimized. The gap between $`\exp(c(\log g)^2)`$ and $`\exp(O(\sqrt{g\log g}))`$ remains. The argument uses $`\Gamma`$ only through the number of possible sets $`U`$, and for $`\varepsilon`$ much smaller than $`1/\log n`$ the term $`n/\varepsilon`$ exceeds the entropy $`\frac12n\log n`$ of the types. So it cannot give more than $`\exp(O((\log g)^2))`$ in this form.

## References

* [B] B. Bollobás, *The asymptotic number of unlabelled regular graphs*, J. London Math. Soc. (2) 26 (1982), 201–206.
* [BFMT] M. Bin, N. Fuladi, A. de Mesmay, R. Tinarrage, [*Universal families of curves and shortest path embeddings on surfaces*](https://arxiv.org/abs/2612.16880v1), arXiv:2612.16880v1, 2026.
* [Bu] P. Buser, *Geometry and spectra of compact Riemann surfaces*, Birkhäuser, 1992.
* [CS] K. L. Clarkson, P. W. Shor, *Applications of random sampling in computational geometry, II*, Discrete Comput. Geom. 4 (1989), 387–421.
* [G] J. E. Greene, [*On curves intersecting at most once, II*](https://arxiv.org/abs/1811.01413), arXiv:1811.01413, 2018.
* [S] J. R. Stallings, *Topology of finite graphs*, Invent. Math. 71 (1983), 551–565.
