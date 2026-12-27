# Rigidity expanders of degree 2d

Issue: https://github.com/1337isnot1337/solved-conjectures/issues/3584

## 1. Results

All graphs are finite and simple unless a tree is mentioned. Let $`G=(V,E)`$ be a graph and let $`p:V\to\mathbb R^d`$ be a map. For an edge $`uv`$ with $`p(u)\ne p(v)`$ let $`x_{uv}`$ be the unit vector $`(p(u)-p(v))/|p(u)-p(v)|`$, and let $`x_{uv}=0`$ if $`p(u)=p(v)`$. The sign of $`x_{uv}`$ plays no role below. The *stiffness matrix* $`L(G,p)`$ is the matrix of the quadratic form

```math
f\longmapsto\sum_{uv\in E}\langle f(u)-f(v),x_{uv}\rangle^2,\qquad f:V\to\mathbb R^d .
```

Put $`D=\binom{d+1}2`$ and write $`\lambda_1\le\lambda_2\le\dots`$ for eigenvalues in increasing order. The *$`d`$-dimensional algebraic connectivity* of $`G`$ is $`a_d(G)=\sup_p\lambda_{D+1}(L(G,p))`$. Jordán and Tanigawa introduced it. For $`d=1`$ it is the usual algebraic connectivity.

**Conjecture (Jordán and Tanigawa for $`d=2`$; Lew, Nevo, Peled and Raz for all $`d`$).** The maximum of $`a_d(G)`$ over all $`2d`$-regular graphs $`G`$ on $`n`$ vertices tends to $`0`$ as $`n\to\infty`$.

The conjecture is true for $`d=1`$, where $`G`$ is a union of cycles.

**Theorem 1.** For every $`d\ge2`$ there are a constant $`c_d>0`$ and $`2d`$-regular graphs $`G`$ with arbitrarily many vertices such that $`a_d(G)\ge c_d`$. So the conjecture is false for every $`d\ge2`$.

**Theorem 2.** There are 4-regular graphs $`G`$ with $`8m`$ vertices and $`a_2(G)\ge\frac1{2500}`$ for every sufficiently large $`m`$.

Lew, Nevo, Peled and Raz proved that families of $`k`$-regular graphs of increasing size with $`a_d`$ bounded below by a positive constant exist for all $`k\ge2d+1`$, and that they do not exist for $`k\lt2d`$. With Theorem 1, for $`d\ge2`$ such families exist exactly for $`k\ge2d`$.

**Plan.** We define a condition on a framework, called *contracting*, that passes to covers, to products and to nearby frameworks (Section 2). It implies a spectral gap at $`0`$ on the universal cover, which is a tree (Section 3). Two small examples in dimensions 2 and 3 are contracting (Section 4), and products of them give all $`d\ge2`$. A suitable finite cover is rigid (Section 5). A theorem of Bordenave and Collins on random lifts then gives arbitrarily large graphs (Section 6).

## 2. Contracting frameworks

Let $`B`$ be a $`2d`$-regular graph, finite or infinite, with an orientation in which every vertex $`v`$ has a set $`\mathrm{In}(v)`$ of $`d`$ incoming edges and a set $`\mathrm{Out}(v)`$ of $`d`$ outgoing edges. Let $`p:V(B)\to\mathbb R^d`$. The framework $`(B,p)`$ with this orientation is *contracting* if the following holds.

- (C1) $`p(u)\ne p(v)`$ for all edges $`uv`$.
- (C2) For every $`v`$ the vectors $`x_i`$ with $`i\in\mathrm{In}(v)`$ are a basis of $`\mathbb R^d`$. For $`o\in\mathrm{Out}(v)`$ write $`x_o=\sum_{i\in\mathrm{In}(v)}\lambda_{i,o}x_i`$.
- (C3) There are numbers $`u_e\gt0`$, $`e\in E(B)`$, such that $`\sum_{i\in\mathrm{In}(v)}\lambda_{i,o}^2u_i\lt u_o`$ for every $`v`$ and every $`o\in\mathrm{Out}(v)`$.

**Lemma 1.**

1. Let $`\pi:G\to B`$ be a covering of graphs and let $`(B,p)`$ be contracting. Then $`(G,p\circ\pi)`$ is contracting.
2. Let $`(B_1,p_1)`$ and $`(B_2,p_2)`$ be contracting in $`\mathbb R^{d_1}`$ and $`\mathbb R^{d_2}`$. Then the Cartesian product $`B_1\square B_2`$ with the map $`(v_1,v_2)\mapsto(p_1(v_1),p_2(v_2))`$ is contracting in $`\mathbb R^{d_1+d_2}`$.
3. Let $`B`$ be finite and let $`(B,p)`$ be contracting. Then $`(B,p')`$ is contracting for all $`p'`$ in a neighbourhood of $`p`$.

*Proof.* For 1, lift the orientation and the numbers $`u_e`$.

For 2, every edge of the product moves in one factor. Give it the orientation and the number $`u_e`$ of its projection to that factor. The incoming vectors at $`(v_1,v_2)`$ are the incoming vectors at $`v_1`$, which form a basis of $`\mathbb R^{d_1}\times0`$, and those at $`v_2`$, which form a basis of $`0\times\mathbb R^{d_2}`$. An outgoing vector lies in one of the two subspaces, so its coefficients are those in the factor.

For 3, conditions (C1), (C2) and, with fixed $`u_e`$, (C3) consist of finitely many strict inequalities between continuous functions of $`p`$. ∎

**Lemma 2.** Let $`B`$ be finite and let $`(B,p)`$ be contracting. There are positive numbers $`w_e`$ and $`h_e`$, $`e\in E(B)`$, such that for every vertex $`v`$

```math
\sum_{o\in\mathrm{Out}(v)}\lambda_{i,o}^2w_o\lt w_i\quad(i\in\mathrm{In}(v)),\qquad
\sum_{i\in\mathrm{In}(v)}\lambda_{i,o}^2(1+h_i)\lt h_o\quad(o\in\mathrm{Out}(v)).
```

*Proof.* Let $`S`$ be the matrix with rows and columns indexed by $`E(B)`$, with $`S_{i,o}=\lambda_{i,o}^2`$ if $`i\in\mathrm{In}(v)`$ and $`o\in\mathrm{Out}(v)`$ for a vertex $`v`$, and $`S_{i,o}=0`$ otherwise. An edge $`i`$ is incoming at only one vertex, so this is well defined. Condition (C3) says that $`S^Tu\le\theta u`$ for some $`\theta\lt1`$. Then $`(S^T)^ku\le\theta^ku`$. Since $`S\ge0`$ and $`u\gt0`$, the series $`N=\sum_{k\ge0}S^k`$ converges. It is nonnegative with diagonal entries at least $`1`$. Let $`\mathbf 1`$ be the vector of ones. Put $`w=N\mathbf 1`$ and $`h=N^T(\mathbf 1+S^T\mathbf 1)`$. Both are positive, $`w-Sw=\mathbf 1`$, and $`h-S^Th=\mathbf 1+S^T\mathbf 1`$, so $`h\gt S^T(\mathbf 1+h)`$. ∎

## 3. The inequality on trees

**Lemma 3.** Let $`B`$ be finite and let $`(B,p)`$ be contracting, $`d\ge2`$. There is $`c\gt0`$ such that for every tree $`T`$ with a covering $`\pi:T\to B`$ and every $`f:V(T)\to\mathbb R^d`$ with finite support

```math
\sum_{zv\in E(T)}\langle f(z)-f(v),x_{\pi(zv)}\rangle^2\ \ge\ c\sum_{v\in V(T)}|f(v)|^2 .
```

*Proof.* For real $`\alpha,\beta`$ and $`q\lt1`$,

```math
(\alpha-\beta)^2=q\alpha^2-\frac q{1-q}\beta^2+\frac{((1-q)\alpha-\beta)^2}{1-q}\ \ge\ q\alpha^2-\frac q{1-q}\beta^2 .\tag{1}
```

The number $`q`$ may be negative.

The tree $`T`$ is $`2d`$-regular, hence infinite. Fix an infinite path $`R`$ without repeated vertices that starts at some vertex. For every vertex $`v`$ there is a unique infinite path from $`v`$ without repeated vertices that ends in $`R`$, that is, coincides with $`R`$ from some point on. Let the *parent* of $`v`$ be the second vertex on this path. For an edge $`zv`$ exactly one end is the parent of the other. So every vertex has one parent and $`2d-1`$ children.

We keep the orientation lifted from $`B`$ and write $`x_e,\lambda_{i,o},w_e,h_e`$ for the lifted quantities, with $`w`$ and $`h`$ from Lemma 2. Let $`\varepsilon\gt0`$. Apply (1) to every edge $`e=zv`$ with parent $`z`$ and child $`v`$, with $`\alpha=\langle f(z),x_e\rangle`$, $`\beta=\langle f(v),x_e\rangle`$ and

```math
q=-\varepsilon w_e\ \text{ if the child is the head of } e,\qquad q=\frac1{1+h_e}\ \text{ if the child is the tail of } e .
```

In the first case $`-\frac q{1-q}=\frac{\varepsilon w_e}{1+\varepsilon w_e}`$, in the second case $`-\frac q{1-q}=-\frac1{h_e}`$.

Sum over all edges and collect the terms with $`f(v)`$ for each vertex $`v`$. The sum on the left of the lemma is at least $`\sum_vQ_v(f(v))`$ for quadratic forms $`Q_v`$ that we now describe. For $`y\in\mathbb R^d`$ put $`a_i=\langle y,x_i\rangle`$ for $`i\in\mathrm{In}(v)`$ and $`b_o=\langle y,x_o\rangle=\sum_i\lambda_{i,o}a_i`$ for $`o\in\mathrm{Out}(v)`$. By (C2) the numbers $`a_i`$ are linear coordinates of $`y`$. If $`i\in\mathrm{In}(v)`$ leads to a child, then the child is the tail of $`i`$. If $`o\in\mathrm{Out}(v)`$ leads to a child, then the child is the head of $`o`$. So there are two cases.

*Case A: the edge to the parent is an incoming edge $`j`$ of $`v`$.* Then $`v`$ is the child and the head of $`j`$, and

```math
Q_v(y)=\sum_{i\ne j}\frac{a_i^2}{1+h_i}+\frac{\varepsilon w_j}{1+\varepsilon w_j}a_j^2-\varepsilon\sum_{o\in\mathrm{Out}(v)}w_ob_o^2 .
```

*Case B: the edge to the parent is an outgoing edge $`r`$ of $`v`$.* Then $`v`$ is the child and the tail of $`r`$, and

```math
Q_v(y)=\sum_{i\in\mathrm{In}(v)}\frac{a_i^2}{1+h_i}-\frac{b_r^2}{h_r}-\varepsilon\sum_{o\in\mathrm{Out}(v),\,o\ne r}w_ob_o^2 .
```

We claim that $`Q_v`$ is positive definite in both cases when $`\varepsilon`$ is small.

Case B: by the Cauchy–Schwarz inequality and Lemma 2, for $`y\ne0`$,

```math
b_r^2\le\Big(\sum_i\lambda_{i,r}^2(1+h_i)\Big)\Big(\sum_i\frac{a_i^2}{1+h_i}\Big)\lt h_r\sum_i\frac{a_i^2}{1+h_i}.
```

So $`Q_v`$ is positive definite for $`\varepsilon=0`$, and hence for all small $`\varepsilon\gt0`$.

Case A: let $`a'`$ be the vector of the $`a_i`$ with $`i\ne j`$. The coefficient of $`a_j^2`$ is $`\varepsilon\Big(\frac{w_j}{1+\varepsilon w_j}-\sum_ow_o\lambda_{j,o}^2\Big)`$. By Lemma 2 the number $`\delta=w_j-\sum_ow_o\lambda_{j,o}^2`$ is positive, so for small $`\varepsilon`$ this coefficient is at least $`\varepsilon\delta/2`$. There are constants $`K,m\gt0`$ that do not depend on $`\varepsilon`$ such that the terms with $`a_ja_i`$, $`i\ne j`$, have total absolute value at most $`\varepsilon K|a_j||a'|`$, and the terms without $`a_j`$ add up to at least $`(m-\varepsilon K)|a'|^2`$. Hence

```math
Q_v(y)\ge\frac{\varepsilon\delta}2a_j^2-\varepsilon K|a_j||a'|+(m-\varepsilon K)|a'|^2 ,
```

which is positive definite when $`\varepsilon^2K^2\lt2\varepsilon\delta(m-\varepsilon K)`$, that is, for all small $`\varepsilon\gt0`$.

The form $`Q_v`$ depends only on $`\pi(v)`$ and on the edge of $`B`$ under the edge to the parent. There are finitely many such pairs. So one $`\varepsilon\gt0`$ works for all of them, and there is $`c\gt0`$ with $`Q_v(y)\ge c|y|^2`$ for all $`v`$ and $`y`$. ∎

## 4. Two examples

**Lemma 4.** Let $`d=2`$ and let $`a,b\in\mathbb R^2`$ be linearly independent multiples of the two incoming vectors at a vertex $`v`$, with $`\langle a,b\rangle\gt0`$. Let the direction of an outgoing edge $`o`$ be a multiple of $`sa+tb`$ with $`s,t\gt0`$. Then $`\sum_i\lambda_{i,o}^2\lt1`$.

*Proof.* The sum is $`(s^2|a|^2+t^2|b|^2)/|sa+tb|^2`$, and $`|sa+tb|^2=s^2|a|^2+t^2|b|^2+2st\langle a,b\rangle`$. ∎

**The graph $`B_2`$.** It has the vertices $`0,\dots,7`$ at the points

```math
(2,-1),\ (-3,-1),\ (-1,-4),\ (-2,0),\ (-4,1),\ (3,4),\ (4,-2),\ (2,-3)
```

and the 16 oriented edges of the following table. The vectors $`a,b`$ are multiples of the vectors from the tails of the incoming edges to $`v`$. The last column writes a multiple of the vector from $`v`$ to the head as $`sa+tb`$.

| $`v`$ | tails of incoming edges | $`a`$, $`b`$ | $`\langle a,b\rangle`$ | heads of outgoing edges with $`sa+tb`$ |
| --- | --- | --- | --- | --- |
| 0 | 5, 3 | (−1,−5), (4,−1) | 1 | 7: (0,−2) = (8a+2b)/21; 6: (2,−1) = (2a+11b)/21 |
| 1 | 5, 2 | (−6,−5), (2,−3) | 3 | 4: (1,−2) = (a+17b)/28; 3: (−1,−1) = (5a+b)/28 |
| 2 | 6, 4 | (−5,−2), (−3,5) | 5 | 7: (−3,−1) = (18a+b)/31; 1: (−2,3) = (a+19b)/31 |
| 3 | 1, 4 | (1,1), (2,−1) | 1 | 0: (4,−1) = (2a+5b)/3; 5: (5,4) = (13a+b)/3 |
| 4 | 1, 6 | (−1,2), (−8,3) | 14 | 2: (−3,5) = (31a+b)/13; 3: (−2,1) = (2a+3b)/13 |
| 5 | 7, 3 | (1,7), (5,4) | 33 | 0: (1,5) = (21a+2b)/31; 1: (6,5) = (a+37b)/31 |
| 6 | 0, 7 | (2,−1), (2,1) | 3 | 2: (5,2) = (a+9b)/4; 4: (8,−3) = (7a+b)/2 |
| 7 | 0, 2 | (0,−2), (−3,−1) | 2 | 5: (−1,−7) = (10a+b)/3; 6: (−2,−1) = (a+4b)/6 |

By Lemma 4 condition (C3) holds with $`u_e=1`$ for all $`e`$. So $`B_2`$ with these points is contracting in $`\mathbb R^2`$. It is a simple connected 4-regular graph, and it contains the triangle $`0,5,7`$.

**The graph $`B_3`$.** It has the vertices $`0,\dots,8`$ at the points

```math
(2,-1,-2),\ (1,0,-1),\ (2,-1,1),\ (-2,0,1),\ (2,-2,0),\ (-1,-2,0),\ (0,-1,-2),\ (0,0,1),\ (-1,2,2)
```

and 27 oriented edges. The table lists for each $`v`$ the heads of the outgoing edges, with the number $`u_e`$ in brackets.

| $`v`$ | outgoing edges | $`v`$ | outgoing edges | $`v`$ | outgoing edges |
| --- | --- | --- | --- | --- | --- |
| 0 | 1 (46), 2 (100), 3 (54) | 3 | 5 (46), 6 (94), 7 (20) | 6 | 0 (131), 5 (236), 7 (80) |
| 1 | 4 (84), 6 (157), 8 (50) | 4 | 0 (157), 6 (131), 8 (11) | 7 | 2 (18), 4 (8), 5 (22) |
| 2 | 1 (101), 3 (22), 4 (122) | 5 | 1 (120), 2 (94), 8 (21) | 8 | 0 (41), 3 (57), 7 (8) |

This is a simple connected 6-regular graph with the triangle $`0,1,2`$. Conditions (C2) and (C3) are nine determinants and 27 inequalities between rational numbers, because $`\lambda_{i,o}^2=\mu^2|z_i|^2/|z_o|^2`$ when $`z_i,z_o`$ are the integer edge vectors and $`\mu`$ is the coefficient of $`z_i`$ in $`z_o`$. The largest quotient of the two sides of (C3) is less than $`0.996`$. The script [check_expanders.py](check_expanders.py) verifies all of them in exact arithmetic. So $`B_3`$ is contracting in $`\mathbb R^3`$.

## 5. Rigid covers

A framework $`(G,p)`$ in $`\mathbb R^d`$ is *infinitesimally rigid* if $`p(V)`$ is not contained in an affine hyperplane and the kernel of $`L(G,p)`$ has dimension $`D`$. The kernel always contains the $`D`$-dimensional space of the maps $`v\mapsto Ap(v)+t`$ with $`A`$ skew-symmetric. The graph $`G`$ is *$`d`$-rigid* if $`(G,p)`$ is infinitesimally rigid for some $`p`$. Then this holds for all $`p`$ in a dense open set, because the rank of the matrix with the rows $`f\mapsto\langle f(u)-f(v),p(u)-p(v)\rangle`$ is maximal outside a proper algebraic set.

For disjoint sets $`A,A'\subseteq V`$ let $`G[A]`$ be the induced subgraph and let $`G(A,A')`$ be the bipartite graph on $`A\cup A'`$ with all edges of $`G`$ between $`A`$ and $`A'`$.

**Lemma 5** (Lew, Nevo, Peled and Raz, *Rigidity expander graphs*, Theorem 1.3). Let $`|V|\ge d+1`$ and let $`V=A_1\cup\dots\cup A_d`$ be a partition into nonempty sets such that all graphs $`G[A_i]`$ and all graphs $`G(A_i,A_j)`$, $`i\lt j`$, are connected. Then $`G`$ is $`d`$-rigid.

*Proof.* We include a short argument. Let $`e_1,\dots,e_d`$ be the standard basis. Choose distinct numbers $`s_v`$, $`v\in V`$, and put $`p_t(v)=(1+ts_v)e_i`$ for $`v\in A_i`$. As $`t\to0`$, the unit vectors of the edges inside $`A_i`$ are $`\pm e_i`$, and those of the edges between $`A_i`$ and $`A_j`$ converge to $`\pm(e_i-e_j)/\sqrt2`$. Let $`L_0`$ be the limit of $`L(G,p_t)`$ and let $`f`$ be in the kernel of $`L_0`$. Write $`f_i`$ for the coordinates of $`f`$. The edges inside $`A_i`$ show that $`f_i`$ is a constant $`\alpha_i`$ on $`A_i`$. For an edge $`uw`$ with $`u\in A_i`$ and $`w\in A_j`$ we get $`f_i(u)-f_j(u)=f_i(w)-f_j(w)`$, so $`f_j(u)+f_i(w)=\alpha_i+\alpha_j`$. As $`G(A_i,A_j)`$ is connected, $`f_j`$ is a constant $`\beta`$ on $`A_i`$ and $`f_i`$ is the constant $`\alpha_i+\alpha_j-\beta`$ on $`A_j`$. So the kernel of $`L_0`$ has dimension at most $`d+\binom d2=D`$. The dimension of the kernel is upper semicontinuous, so it is at most $`D`$ for $`L(G,p_t)`$ with small $`t`$, and also for $`L(G,p)`$ with $`p`$ close to $`p_t`$. Choose such a $`p`$ whose points do not lie on a hyperplane. ∎

**Lemma 6.** Let $`d\ge2`$ and let $`B`$ be a finite connected $`2d`$-regular graph that is not bipartite. Then $`B`$ has a finite cover $`G`$ that is $`d`$-rigid.

*Proof.* We construct a finite cover $`G`$ with a partition $`V(G)=A_1\cup\dots\cup A_d`$ such that every $`G[A_i]`$ and every $`G(A_i,A_j)`$ is one cycle. By Lemma 5 this is enough.

*Construction.* A *type* is a triple $`(b,i,\kappa)`$ with $`b\in V(B)`$, $`i\in\{1,\dots,d\}`$ and a map $`\kappa`$ from the set of the $`2d`$ edges at $`b`$ to $`\{1,\dots,d\}`$ that takes every value exactly twice. Let $`V(G)`$ be the set of all types and let $`A_i`$ be the set of the types with second entry $`i`$. For an edge $`e=bb'`$ of $`B`$ and $`i,j\in\{1,\dots,d\}`$ let

```math
P=\{(b,i,\kappa):\kappa(e)=j\},\qquad P'=\{(b',j,\kappa'):\kappa'(e)=i\}.
```

Both sets have the same size, namely the number of ways to colour the other $`2d-1`$ edges at a vertex with one colour used once and the other colours used twice. Choose a bijection $`P\to P'`$ and join corresponding types by an edge of $`G`$. Do this for every edge $`e=bb'`$ of $`B`$, with one fixed order of its ends, and for all pairs $`(i,j)`$.

A type $`(b,i,\kappa)`$ then has exactly one edge over each edge $`e`$ at $`b`$. So $`(b,i,\kappa)\mapsto b`$ is a covering $`G\to B`$. The neighbour over $`e`$ lies in $`A_{\kappa(e)}`$. So every vertex of $`G`$ has exactly two neighbours in each $`A_j`$, including its own class. Put $`G_{ii}=G[A_i]`$ and $`G_{ij}=G(A_i,A_j)`$ for $`i\lt j`$. All these graphs are 2-regular, so they are disjoint unions of cycles. Every edge of $`G`$ belongs to exactly one of them.

*Switching.* The *label* of an edge of $`G`$ between $`(b,i,\kappa)`$ and $`(b',j,\kappa')`$ is the unordered pair $`\{(b,i),(b',j)\}`$. Let $`uv`$ and $`u'v'`$ be two edges with the same label, where $`u,u'`$ have the first two entries $`b,i`$ and $`v,v'`$ have the first two entries $`b',j`$. Replace them by $`uv'`$ and $`u'v`$. This changes only one bijection in the construction. So all statements above remain true. If the two edges lie in different cycles of $`G_{ij}`$, then the switching joins these two cycles to one cycle, and the other graphs $`G_{kl}`$ do not change.

Choose the bijections such that the total number of cycles in all graphs $`G_{ij}`$, $`i\le j`$, is as small as possible. Then any two edges with the same label lie in the same cycle.

*One cycle.* Fix $`i\le j`$. For $`b\in V(B)`$ and two different edges $`e,e'`$ at $`b`$ there is a type $`(b,i,\kappa)`$ with $`\kappa(e)=\kappa(e')=j`$. Its two edges in $`G_{ij}`$ over $`e`$ and $`e'`$ lie in one cycle. So all edges of $`G_{ij}`$ at vertices of the form $`(b,i,\cdot)`$ lie in the same cycle $`C(b,i)`$. In the same way all edges of $`G_{ij}`$ at vertices $`(b,j,\cdot)`$ lie in the same cycle $`C(b,j)`$. For every edge $`bb'`$ of $`B`$ there are edges of $`G_{ij}`$ with the label $`\{(b,i),(b',j)\}`$, so $`C(b,i)=C(b',j)`$, and likewise $`C(b,j)=C(b',i)`$. Since $`B`$ is connected and not bipartite, for any two vertices $`b,b''`$ there are walks of even and of odd length from $`b`$ to $`b''`$. So all cycles $`C(b,i)`$ and $`C(b,j)`$, $`b\in V(B)`$, are equal. Hence $`G_{ij}`$ is one cycle. ∎

## 6. Random lifts

Let $`G`$ be a finite graph, with a fixed orientation of its edges in which $`e`$ goes from $`t_e`$ to $`h_e`$. For permutations $`\sigma_e`$ of $`\{1,\dots,n\}`$, $`e\in E(G)`$, the *$`n`$-lift* $`G_n`$ has the vertex set $`V(G)\times\{1,\dots,n\}`$ and the edges between $`(t_e,k)`$ and $`(h_e,\sigma_e(k))`$ for all $`e`$ and $`k`$. It is a cover of $`G`$. It is simple because $`G`$ is simple.

**Lemma 7.** Let $`(G,p)`$ be an infinitesimally rigid framework in $`\mathbb R^d`$ with $`p(u)\ne p(v)`$ for all edges $`uv`$. Suppose that the inequality of Lemma 3 holds with a constant $`c\gt0`$ for all trees $`T`$ that cover $`G`$. Let $`\mu=\lambda_{D+1}(L(G,p))\gt0`$. Then for every $`\varepsilon\gt0`$ and all sufficiently large $`n`$ there is an $`n`$-lift $`G_n`$ of $`G`$ with $`a_d(G_n)\ge\min(\mu,c-\varepsilon)`$.

*Proof.* Choose the permutations $`\sigma_e`$ independently and uniformly at random. Let $`S_e`$ be the permutation matrix with $`S_e\delta_k=\delta_{\sigma_e(k)}`$. Let $`p_n:V(G_n)\to\mathbb R^d`$ be the composition of the covering and $`p`$. On $`(\mathbb R^{V(G)}\otimes\mathbb R^d)\otimes\mathbb R^n`$ we have

```math
L(G_n,p_n)=a_0\otimes1+\sum_{e\in E(G)}\left(a_e\otimes S_e+a_e^T\otimes S_e^{-1}\right),
```

where, with the matrix units $`E_{uv}`$ of $`\mathbb R^{V(G)}`$,

```math
a_0=\sum_e(E_{t_et_e}+E_{h_eh_e})\otimes x_ex_e^T,\qquad a_e=-E_{h_et_e}\otimes x_ex_e^T .
```

Let $`F`$ be the free group with the free generators $`g_e`$, $`e\in E(G)`$, and let $`\lambda`$ be its left regular representation on $`\ell^2(F)`$. Put

```math
L_*=a_0\otimes1+\sum_e\left(a_e\otimes\lambda(g_e)+a_e^T\otimes\lambda(g_e)^{-1}\right).
```

Let $`H_0`$ be the space of all vectors in $`(\mathbb R^{V(G)}\otimes\mathbb R^d)\otimes\mathbb R^n`$ whose sum over $`\{1,\dots,n\}`$ is zero. It is invariant under $`L(G_n,p_n)`$. By a theorem of Bordenave and Collins (*Eigenvalues of random lifts and polynomials of random permutation matrices*, Ann. of Math. 190 (2019), Theorem 2) the Hausdorff distance between the spectrum of $`L(G_n,p_n)`$ on $`H_0`$ and the spectrum of $`L_*`$ converges to $`0`$ in probability as $`n\to\infty`$.

The operator $`L_*`$ is the stiffness operator of an infinite graph. Its vertex set is $`V(G)\times F`$, and its edges join $`(t_e,\gamma)`$ to $`(h_e,g_e\gamma)`$ for all $`e`$ and $`\gamma`$:

```math
\langle f,L_*f\rangle=\sum_e\sum_{\gamma\in F}\langle f(h_e,g_e\gamma)-f(t_e,\gamma),x_e\rangle^2 .
```

This graph is a cover of $`G`$. A closed walk in it that never goes back along the edge it has just used would give a nonempty reduced word in the generators $`g_e^{\pm1}`$ that is equal to $`1`$ in $`F`$. So the graph has no cycles, and each of its components is a tree that covers a component of $`G`$. The graph $`G`$ is connected because it is $`d`$-rigid. By the inequality of Lemma 3 we get $`\langle f,L_*f\rangle\ge c\|f\|^2`$ for all $`f`$ with finite support, and by continuity for all $`f`$. So the spectrum of $`L_*`$ lies in $`[c,\infty)`$.

Hence for all large $`n`$ there is a choice of the permutations such that all eigenvalues of $`L(G_n,p_n)`$ on $`H_0`$ are at least $`c-\varepsilon`$. The orthogonal complement of $`H_0`$ consists of the functions that are constant on the fibres of $`G_n\to G`$. On it $`L(G_n,p_n)`$ acts as $`L(G,p)`$, with the eigenvalue $`0`$ of multiplicity $`D`$ and all other eigenvalues at least $`\mu`$. So $`\lambda_{D+1}(L(G_n,p_n))\ge\min(\mu,c-\varepsilon)`$. ∎

The map $`p_n`$ is not injective. This is allowed in the definition of $`a_d`$. The matrix $`L(G_n,p')`$ depends continuously on $`p'`$ near $`p_n`$, because adjacent vertices have different points. So injective and generic maps $`p'`$ near $`p_n`$ give almost the same bound.

## 7. Proof of Theorem 1

Let $`d\ge2`$ and write $`d=2a+3b`$ with integers $`a,b\ge0`$. Let $`B`$ be the Cartesian product of $`a`$ copies of $`B_2`$ and $`b`$ copies of $`B_3`$, with the product map $`p_0:V(B)\to\mathbb R^d`$. By Lemma 1 the framework $`(B,p_0)`$ is contracting. The graph $`B`$ is simple, connected and $`2d`$-regular, and it contains a triangle, so it is not bipartite.

By Lemma 6 there is a finite cover $`\pi:G\to B`$ that is $`d`$-rigid. By Lemma 1 the framework $`(G,p_0\circ\pi)`$ is contracting, and so is $`(G,p)`$ for all $`p`$ close to $`p_0\circ\pi`$. The set of all $`p`$ for which $`(G,p)`$ is infinitesimally rigid is dense. So we can choose $`p`$ such that $`(G,p)`$ is contracting and infinitesimally rigid.

By Lemma 3, applied to $`(G,p)`$, the assumption of Lemma 7 holds with some $`c\gt0`$. Put $`c_d=\frac12\min(\mu,c)`$ with $`\mu=\lambda_{D+1}(L(G,p))`$. By Lemma 7 there are $`2d`$-regular graphs $`G_n`$ with $`n|V(G)|`$ vertices and $`a_d(G_n)\ge c_d`$ for all large $`n`$. ∎

## 8. Proof of Theorem 2

Take the graph $`B_2`$ with the vertices $`0,\dots,7`$ at the points

```math
(14,-6),\ (-19,-3),\ (-9,-27),\ (-13,1),\ (-20,4),\ (12,23),\ (22,-10),\ (12,-17).
```

Let $`c=\frac1{2400}`$. Suppose that for every ordered pair $`(z,v)`$ of adjacent vertices there is a number $`q(z,v)\lt1`$ such that for every vertex $`v`$ and every neighbour $`z`$ of $`v`$ the matrix

```math
\sum_{w\sim v,\ w\ne z}q(v,w)\,x_{vw}x_{vw}^T-\frac{q(z,v)}{1-q(z,v)}\,x_{vz}x_{vz}^T-c\,I\tag{2}
```

is positive semidefinite. Then the inequality of Lemma 3 holds with this $`c`$. To see this, apply (1) with $`q=q(\pi(z),\pi(v))`$ to every edge of the tree with parent $`z`$ and child $`v`$, and collect the terms at each vertex as in the proof of Lemma 3.

The script [check_expanders.py](check_expanders.py) contains 32 rational numbers $`q(z,v)`$ and verifies in exact arithmetic that all 32 matrices (2) are positive definite. It also verifies that $`L(B_2,p)+\sum_{k=1}^3m_km_k^T-c\,I`$ is positive definite, where $`m_1,m_2,m_3`$ span the space of the maps $`v\mapsto Ap(v)+t`$. So on the orthogonal complement of this space $`L(B_2,p)\ge c`$. This means that $`(B_2,p)`$ is infinitesimally rigid with $`\mu\ge c`$. Lemma 7 with $`\varepsilon=\frac1{2400}-\frac1{2500}`$ gives Theorem 2. ∎

The constant is not optimal. Its small size may explain why computer experiments suggested the limit $`0`$.

## 9. Frameworks of minimally rigid graphs

A graph is *minimally $`d`$-rigid* if it is $`d`$-rigid and loses this property when any edge is removed. Lew, Nevo, Peled and Raz (*Rigidity expander graphs*, Section 8) conjecture that $`a_d(T_n)\to0`$ for minimally $`d`$-rigid graphs $`T_n`$ on $`n`$ vertices with bounded maximum degree. They also state a stronger version that they call "still plausible": for fixed $`d`$ and $`b`$ the supremum of $`\lambda_{d(d+1)+1}(L(T,p))`$ over all frameworks $`(T,p)`$ in $`\mathbb R^d`$, where $`T`$ is minimally $`d`$-rigid with $`n`$ vertices and maximum degree at most $`b`$, tends to $`0`$ as $`n\to\infty`$. They note that it would imply the conjecture that Theorem 1 refutes.

**Corollary 8.** The stronger version is false for every $`d\ge2`$ and every $`b\ge2d`$.

*Proof.* Let $`(G_n,p_n)`$ be the frameworks from the proof of Theorem 1, with $`N`$ vertices and $`dN`$ edges. We have $`\lambda_{D+1}(L(G_n,p_n))\ge c_d\gt0`$. So the edge forms $`f\mapsto\langle f(u)-f(v),x_{uv}\rangle`$ have rank $`dN-D`$. Choose $`dN-D`$ edges with linearly independent forms, and let $`T_n`$ be the graph with these edges. The framework $`(T_n,p_n)`$ is infinitesimally rigid. A $`d`$-rigid graph on $`N\ge d+1`$ vertices has at least $`dN-D`$ edges, so $`T_n`$ is minimally $`d`$-rigid. Its maximum degree is at most $`2d`$. The matrix $`L(T_n,p_n)`$ arises from $`L(G_n,p_n)`$ by subtracting $`D`$ positive semidefinite matrices of rank one. Each of these steps satisfies $`\lambda_k(L)\le\lambda_{k+1}(L-xx^T)`$. So $`\lambda_{2D+1}(L(T_n,p_n))\ge\lambda_{D+1}(L(G_n,p_n))\ge c_d`$, and $`2D=d(d+1)`$. ∎

## 10. What remains open

- The conjecture that $`a_d(T_n)\to0`$ for minimally $`d`$-rigid graphs of bounded degree is not decided here.
- The best constants are not known. For $`k\ge2d`$ let $`c_d(k)`$ be the supremum of $`\liminf a_d(G_n)`$ over all families of $`k`$-regular graphs $`G_n`$ of increasing size. For $`k\ge2d+1`$ Lew, Nevo, Peled and Raz ask for its value. Theorem 1 shows only that $`c_d(2d)\gt0`$ for $`d\ge2`$.
- Theorem 1 gives infinitely many sizes $`n`$, all of them multiples of one number that depends on $`d`$. It says nothing about the other sizes.

Two other conjectures from the same papers were refuted elsewhere in December 2026. The value $`a_d(K_n)=\frac n{2d}`$ [fails for](https://lefttosolve.com/p/arxiv-2304.01306) $`d=3`$ and $`n=9`$, and $`a_d(G)`$ can [increase](https://hexagonmath.org/abs/2612.04430v1) with $`d`$ (Fan and Lu). Neither result is used here, and neither concerns $`2d`$-regular graphs of growing size.

## References

- C. Bordenave and B. Collins, *Eigenvalues of random lifts and polynomials of random permutation matrices*, Ann. of Math. 190 (2019), 811–875, https://arxiv.org/abs/1801.00876 .
- T. Jordán and S. Tanigawa, *Rigidity of random subgraphs and eigenvalues of stiffness matrices*, SIAM J. Discrete Math. 36 (2022), 2367–2392, Conjecture 2, https://egres.elte.hu/tr/egres-20-08.pdf#page=17 .
- A. Lew, E. Nevo, Y. Peled and O. E. Raz, *On the d-dimensional algebraic connectivity of graphs*, Israel J. Math. 256 (2023), Conjecture 6.2, https://arxiv.org/abs/2205.05530 .
- A. Lew, E. Nevo, Y. Peled and O. E. Raz, *Rigidity expander graphs*, Combinatorica 45 (2025), https://arxiv.org/abs/2304.01306 .
