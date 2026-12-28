# Touching graphs of balls in blowups of apex-forests

Claude and Cinna Davis · 27 December 2026 · [Overview](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ball-touching-graph-blowups/README.md) · [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ball-touching-graph-blowups/REVIEW.md)

Graphs are finite and simple. A graph $`G`$ is contained in $`H\boxtimes K_m`$ exactly when its vertices can be mapped to $`V(H)`$ so that at most $`m`$ vertices go to each vertex of $`H`$ and the ends of each edge go to equal or adjacent vertices. An *apex-forest* is a graph that becomes a forest when some vertex is deleted. Its treewidth is at most two.

A *convex body* is a compact convex set with nonempty interior in $`\mathbb R^d`$. It is *$`\alpha`$-fat* if it contains a ball whose radius is the diameter of the body divided by $`\alpha`$. Balls are $`2`$-fat. A family of convex bodies has *ply* at most $`k`$ if no point is in the interior of more than $`k`$ of them. The intersection graph of a family has the members of the family as vertices, and two members are adjacent if they have a common point. For balls with disjoint interiors this is the *touching graph*, and the ply is one.

**Theorem 1.** For all $`d\ge2`$, $`\alpha\ge2`$ and $`k\ge1`$ there is a constant $`c`$ such that the intersection graph of every family of $`n`$ $`\alpha`$-fat convex bodies of ply at most $`k`$ in $`\mathbb R^d`$ is contained in $`H\boxtimes K_m`$ for some apex-forest $`H`$ and some $`m\le cn^{1-1/d}`$.

[Dvořák and Wood](https://arxiv.org/pdf/2208.10074#page=5) ask the following in Open Problem 6. Let $`\mathcal G`$ be a hereditary class whose $`n`$-vertex graphs have balanced separators of order $`O(n^{1-\epsilon})`$. Is there a constant $`c`$ such that every $`n`$-vertex graph in $`\mathcal G`$ is contained in $`H\boxtimes K_m`$ for some $`H`$ of treewidth at most $`c`$ and some $`m=O(n^{1-\epsilon})`$? The first of the [special cases that they list as unsolved](https://arxiv.org/pdf/2208.10074#page=22) is the class of touching graphs of balls in $`\mathbb R^3`$, where $`1-\epsilon=\frac23`$. Theorem 1 answers this case, with treewidth at most two.

The order $`n^{1-1/d}`$ is best possible for every bound on the treewidth of $`H`$. The $`d`$-dimensional grid with $`n=N^d`$ vertices is the touching graph of balls of radius $`\frac12`$ and has treewidth of order $`N^{d-1}`$, and $`H\boxtimes K_m`$ has treewidth less than $`(\mathrm{tw}(H)+1)m`$.

The proof follows our [proof for minor-closed classes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/PROOF.md), with other exponents. It is written out in full here. The only outside facts are in Lemma 4 for $`d=2`$, which is taken from that proof.

## 1. The property that is used

Let $`p\ge2`$ be a real number. A class $`\mathcal G`$ of graphs has *cuts of exponent* $`p`$ if it is closed under taking induced subgraphs, there is $`e_0\ge1`$ such that every graph in $`\mathcal G`$ with $`\mu`$ vertices has at most $`e_0\mu/2`$ edges, and there are constants $`A,A_0\ge1`$ and $`0\lt\sigma\le\frac12`$ with the following property.

> **(P)** Let $`F\in\mathcal G`$ be nonempty and let $`\nu`$ be a measure on $`V(F)`$ with $`\nu(v)\lt\nu(V(F))/A_0`$ for every vertex $`v`$. Then there are closed intervals $`I_v\subseteq[0,1]`$ for $`v\in V(F)`$, possibly single points, such that
>
> (a) $`I_u\cap I_v\ne\emptyset`$ for every edge $`uv`$,
>
> (b) $`\sum_v|I_v|^p\le A^p`$,
>
> (c) $`\nu(\{v:0\in I_v\})\ge\sigma\nu(V(F))`$ and $`\nu(\{v:1\in I_v\})\ge\sigma\nu(V(F))`$.

All measures are finite and nonnegative, and $`\nu(v)`$ means $`\nu(\{v\})`$.

**Theorem 2.** Let $`\mathcal G`$ have cuts of exponent $`p\ge2`$. Then there is a constant $`c`$ such that every $`n`$-vertex graph $`G\in\mathcal G`$ has a set $`X`$ of at most $`cn^{1-1/p}`$ vertices for which $`G-X`$ has a tree-partition of width at most $`cn^{1-1/p}`$.

Here a *tree-partition* of a graph is a partition of its vertices into sets, called bags, that are indexed by the nodes of a tree, such that the ends of each edge are in the same bag or in bags of adjacent nodes. Its *width* is the size of a largest bag. If the set $`X`$ goes to an additional vertex that is joined to the whole tree, we see that $`G`$ is contained in $`H\boxtimes K_m`$ for an apex-forest $`H`$ and some $`m\le cn^{1-1/p}`$. So Theorem 1 follows from Theorem 2 and the next lemma.

**Lemma 1.** For fixed $`d\ge2`$, $`\alpha\ge2`$ and $`k\ge1`$, the class of intersection graphs of finite families of $`\alpha`$-fat convex bodies of ply at most $`k`$ in $`\mathbb R^d`$ has cuts of exponent $`d`$.

*Proof.* The class is closed under taking induced subgraphs. We use the following remark. If $`O`$ is an $`\alpha`$-fat convex body, $`x\in O`$ and $`0\lt\delta\le\mathrm{diam}(O)`$, then the image of $`O`$ under the homothety with centre $`x`$ and ratio $`\delta/\mathrm{diam}(O)`$ is contained in $`O`$ because $`O`$ is convex. It has diameter $`\delta`$ and contains a ball of radius $`\delta/\alpha`$. So the interior of $`O`$ contains an open ball of radius $`\delta/\alpha`$ all of whose points have distance at most $`\delta`$ from $`x`$.

*Edges.* Let $`O`$ be a member of the family with diameter $`\delta`$ and let $`y\in O`$. For every other member $`O'`$ of diameter at least $`\delta`$ that meets $`O`$, the remark gives an open ball of radius $`\delta/\alpha`$ in the interior of $`O'`$ whose points have distance at most $`2\delta`$ from $`y`$. No point is in more than $`k`$ of these balls. Comparing volumes, there are at most $`k(2\alpha)^d`$ such members $`O'`$. So a graph with $`\mu`$ vertices has at most $`k(2\alpha)^d\mu`$ edges, and we take $`e_0=2k(2\alpha)^d`$.

*Property (P).* Let $`F`$ be the intersection graph of the bodies $`O_v`$, $`v\in V(F)`$. Let $`\nu(V(F))=1`$. For every $`v`$ choose a ball of radius $`\mathrm{diam}(O_v)/\alpha`$ in $`O_v`$ and let $`z_v`$ be its centre. At most $`k`$ of the points $`z_v`$ are equal, because $`z_v`$ is in the interior of $`O_v`$. Let $`N\ge1`$ be a number, depending only on $`d`$, such that a closed ball of radius $`\frac32`$ can be covered by $`N`$ closed balls of radius $`\frac34`$. Let $`\sigma=\frac1{N+1}`$ and $`A_0=k(N+1)`$.

Let $`r`$ be the least radius of a closed ball that contains points $`z_v`$ of total measure at least $`\sigma`$. It exists because there are finitely many points, and $`r>0`$ because vertices with the same point $`z_v`$ have total measure less than $`k/A_0=\sigma`$. Scale and translate so that $`r=1`$ and such a ball has its centre at the origin. Let $`B(R)`$ be the closed ball of radius $`R`$ around the origin. Every closed ball of radius $`\frac34`$ contains points of measure less than $`\sigma`$. So $`B(\frac32)`$ contains points of measure less than $`N\sigma=1-\sigma`$.

Let $`\varphi(x)=\min\{1,\max\{0,4x-5\}\}`$ and $`I_v=\{\varphi(|y|):y\in O_v\}`$. This is a closed interval because $`O_v`$ is compact and connected, and (a) holds because adjacent bodies have a common point. If $`z_v\in B(1)`$, then $`0\in I_v`$. If $`z_v\notin B(\frac32)`$, then $`1\in I_v`$. This gives (c).

For (b) let $`\delta_v=\min\{\mathrm{diam}(O_v),1\}`$. Then $`|I_v|\le\min\{1,4\,\mathrm{diam}(O_v)\}\le4\delta_v`$. If $`|I_v|>0`$, then $`O_v`$ contains a point $`x\in B(\frac32)`$, and by the remark the interior of $`O_v`$ contains an open ball of radius $`\delta_v/\alpha`$ that lies in $`B(\frac52)`$. Comparing volumes, the sum of $`(\delta_v/\alpha)^d`$ over these $`v`$ is at most $`k(\frac52)^d`$. So $`\sum_v|I_v|^d\le k(10\alpha)^d`$, and (b) holds with $`A=10\alpha k^{1/d}`$. ∎

From now on let $`\mathcal G`$ have cuts of exponent $`p\ge2`$ with the constants $`e_0,A,A_0,\sigma`$. Let
```math
\varepsilon=\frac1p\in(0,\tfrac12],\qquad p'=\frac p{p-1}=\frac1{1-\varepsilon},\qquad m=n^{1-\varepsilon}.
```
The constants $`C,C_1,K,B`$ depend only on $`p,e_0,A,A_0,\sigma`$, and $`C`$ may change from line to line. If $`n`$ is bounded by a constant, Theorem 2 holds with $`X=V(G)`$. So $`n`$ is assumed to be large.

**Idea.** Cut the graph into regions in rounds. After round $`j`$ the regions have $`O(n/D_j)`$ vertices, where $`D_j`$ grows doubly exponentially. The bag of a region in round $`j`$ contains the vertices on the new cuts. The next bags must contain all neighbours of this bag. So a cut must move by one step in every later round, and vertices of high degree near a cut are a problem. Each cut is made together with a sequence of parallel copies, one for each later round. Vertices of high degree that lie on a copy are deleted, where the degree threshold depends on the round in which the copy is used. All cuts are random, and Hölder's inequality controls all relevant costs.

**Parallel copies.** Let $`F,\nu,I_v`$ be as in (P). Let $`t\ge0`$ be an integer and let $`\gamma>0`$ with $`t\gamma\le\frac18`$. For $`\theta\in[\frac14,\frac34]`$ and $`-t\le k\le t`$ let $`\theta_k=\theta+k\gamma`$, which is in $`[\frac18,\frac78]`$. Let $`X_\theta`$ be the set of $`v`$ such that $`I_v`$ contains at least two of the points $`\theta_k`$. For $`v\in V(F)\setminus X_\theta`$ define the *depth* of $`v`$ and the sets $`S_\theta(k)`$ and $`P_\theta(k)`$ as follows.

* If $`\theta_k\in I_v`$ or $`\theta_{-k}\in I_v`$ with $`0\le k\le t`$, then $`v\in S_\theta(k)`$ and $`v`$ has depth $`2k`$.
* If $`I_v`$ is contained in the open interval $`(\theta_{k-1},\theta_k)`$ or $`(\theta_{-k},\theta_{-k+1})`$ with $`1\le k\le t`$, then $`v\in P_\theta(k)`$ and $`v`$ has depth $`2k-1`$.
* Otherwise $`I_v`$ is to the right of $`\theta_t`$ or to the left of $`\theta_{-t}`$, and $`v`$ has depth $`2t+1`$.

Let $`U^-`$ and $`U^+`$ be the sets of $`v\notin X_\theta\cup S_\theta(0)`$ such that $`I_v`$ is to the left and to the right of $`\theta`$, respectively. So $`V(F)`$ is the disjoint union of $`X_\theta,S_\theta(0),U^-,U^+`$.

**Lemma 2.**

* (a) $`\nu(U^-),\nu(U^+)\le(1-\sigma)\nu(V(F))`$.
* (b) No vertex of $`U^-`$ is adjacent to a vertex of $`U^+`$.
* (c) Let $`uv`$ be an edge of $`F-X_\theta`$. If $`v\in S_\theta(k)`$, then $`u`$ has depth at most $`2k+2`$. If $`v\in P_\theta(k)`$, then $`u`$ has depth at most $`2k`$.
* (d) Let $`\theta`$ be uniformly distributed in $`[\frac14,\frac34]`$. For every $`w:V(F)\to[0,\infty)`$ and every $`k`$, the expectation of $`\sum_{v\in S_\theta(k)}w(v)`$ is at most $`4A(\sum_vw(v)^{p'})^{1-\varepsilon}`$. The expectation of $`\sum_{k\ge1}|P_\theta(k)|`$ is at most $`4t\gamma|V(F)|`$. The expectation of $`|X_\theta|`$ is at most $`(4t+2)A^p\gamma^{1-p}`$.

*Proof.* (a) If $`1\in I_v`$, then $`v\notin U^-`$. If $`0\in I_v`$, then $`v\notin U^+`$. Use (P)(c).

(b) and (c) use (P)(a). For (b) this is clear. For (c) let first $`v\in S_\theta(k)`$, where by symmetry $`\theta_k\in I_v`$. If $`k=t`$ there is nothing to prove, so let $`k\lt t`$. Since $`v\notin X_\theta`$, the points $`\theta_{-k-1}`$ and $`\theta_{k+1}`$ are not in $`I_v`$, so $`I_v\subseteq(\theta_{-k-1},\theta_{k+1})`$. So $`I_u`$ meets this open interval. Then $`I_u`$ is contained in it or contains one of its ends, and $`u`$ has depth at most $`2k+2`$. If $`v\in P_\theta(k)`$, then $`I_v\subseteq(\theta_{-k},\theta_k)`$, and in the same way $`u`$ has depth at most $`2k`$.

(d) The probability that $`\theta_k\in I_v`$ is at most $`2|I_v|`$. So the first expectation is at most $`\sum_v4|I_v|w(v)`$, and Hölder's inequality with the exponents $`p`$ and $`p'`$ and (P)(b) give the bound. A given $`I_v`$ is contained in $`(\theta_{k-1},\theta_k)`$ with probability at most $`2\gamma`$, and there are $`2t`$ such intervals. If $`v\in X_\theta`$, then $`|I_v|\ge\gamma`$, and $`I_v`$ contains one of the $`2t+1`$ points $`\theta_k`$. So the last expectation is at most the sum of $`(4t+2)|I_v|`$ over all $`v`$ with $`|I_v|\ge\gamma`$, and $`|I_v|\le|I_v|^p\gamma^{1-p}`$ for these $`v`$. ∎

**Lemma 3.** If $`F\in\mathcal G`$ has $`\mu_0`$ vertices and $`r\ge1`$, then there is a set $`Y`$ of at most $`C\mu_0r^{-\varepsilon}`$ vertices such that every component of $`F-Y`$ has at most $`r`$ vertices.

*Proof.* If $`r\lt A_0`$, let $`Y=V(F)`$. Let $`r\ge A_0`$. As long as there is a component with $`\mu>r`$ vertices, apply Lemma 2 to it with the counting measure and $`t=0`$. Then $`X_\theta=\emptyset`$, and for some $`\theta`$ the set $`S_\theta(0)`$ has at most $`4A\mu^{1-\varepsilon}`$ vertices. Delete it. All components of the rest have at most $`(1-\sigma)\mu`$ vertices. For $`a\ge0`$ consider the components with $`2^ar\lt\mu\le2^{a+1}r`$ that are cut in this process. Two of them are disjoint or one contains the other, and at most $`C`$ of them form a chain. So there are at most $`C\mu_0/(2^ar)`$ of them, and they contribute at most $`C\mu_0(2^ar)^{-1}(2^{a+1}r)^{1-\varepsilon}`$ vertices. Sum over $`a`$. ∎

## 2. Rounds and degree thresholds

Let $`G\in\mathcal G`$ have $`n`$ vertices and let $`d_v`$ be the degree of $`v`$ in $`G`$. Let $`X_0`$ be the set of vertices with $`d_v>m`$. Since $`\sum_vd_v\le e_0n`$, $`|X_0|\le e_0n^\varepsilon\le e_0m`$. Let $`G_0=G-X_0`$.

Let $`s\ge1`$ be the largest integer with $`16^{(p^s-1)/(p-1)}\le n^{\varepsilon^2}`$, and let $`L`$ be the number with $`L^{(p^s-1)/(p-1)}=n^{\varepsilon^2}`$. Then $`L\ge16`$. By the choice of $`s`$, $`L\le16^{(p^{s+1}-1)/(p^s-1)}\le16^{p+1}`$, where the last step uses $`p^s\ge p`$. Let
```math
D_j=L^{(p^j-1)/(p-1)}\qquad(0\le j\le s).
```
So $`D_0=1`$, $`D_1=L`$, $`D_s=n^{\varepsilon^2}`$ and $`D_j=LD_{j-1}^p`$ for $`j\ge1`$. Hence $`D_j/D_{j-1}=LD_{j-1}^{p-1}`$ is at least $`16`$ for $`j\ge1`$ and at least $`L^p\ge16^p`$ for $`j\ge2`$. This gives
```math
\frac{D_i}{D_j}\le16^{-(j-i)}\ \ (0\le i\le j),\qquad\left(\frac{D_i}{D_j}\right)^\varepsilon\le16^{-(j-i)}\ \ (1\le i\le j).\tag{1}
```
Also $`D_{s-1}\le D_s^\varepsilon=n^{\varepsilon^3}`$, and $`s\le C\log\log n`$.

For $`U\subseteq V(G_0)`$ and an integer $`\tau\ge1`$ let
```math
M_U(\tau)=\sum_{v\in U,\ d_v\lt\tau}d_v^{p'},\qquad N_U(\tau)=|\{v\in U:d_v\ge\tau\}|.
```
For $`1\le j\le s`$ let $`\tau_j`$ be the largest integer $`\tau\le\lfloor m\rfloor+1`$ with $`M_{V(G_0)}(\tau)\le nD_j`$. It exists because $`M_{V(G_0)}(1)=0`$, and $`\tau_j\ge2`$ because $`M_{V(G_0)}(2)\le n`$. We write $`N(\tau)`$ for $`N_{V(G_0)}(\tau)`$.

**Lemma 4.** $`\sum_{j=1}^sD_j^\varepsilon N(\tau_j)^{1-\varepsilon}\le Cm`$.

*Proof.* Let $`p>2`$. If $`\tau_j=\lfloor m\rfloor+1`$, then $`N(\tau_j)=0`$. For the other $`j`$ the choice of $`\tau_j`$ gives
```math
nD_j\lt M_{V(G_0)}(\tau_j+1)=\sum_{v\in V(G_0),\ d_v\le\tau_j}d_v^{p'}\le\tau_j^{p'-1}\sum_vd_v\le e_0n\tau_j^{1/(p-1)}.
```
So $`\tau_j\ge(D_j/e_0)^{p-1}`$ and $`N(\tau_j)\le e_0n/\tau_j\le CnD_j^{-(p-1)}`$. Hence
```math
D_j^\varepsilon N(\tau_j)^{1-\varepsilon}\le Cn^{1-\varepsilon}D_j^{\varepsilon-(p-1)(1-\varepsilon)}=CmD_j^{-(p-2)},
```
because $`\varepsilon-(p-1)(1-\varepsilon)=\frac{1-(p-1)^2}p=-(p-2)`$. Since $`D_j\ge16^j`$, the sum over $`j`$ is at most $`Cm`$.

Let $`p=2`$. Then $`p'=2`$, $`m=\sqrt n`$, and the statement is [Lemma 4 of the proof for minor-closed classes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/PROOF.md). The proof there uses only that $`\sum_vd_v\le e_0n`$, the definition of $`\tau_j`$, and that $`D_j\ge16D_{j-1}`$. ∎

## 3. Construction

For $`1\le i\le s-1`$ let $`\gamma_i=D_i^{1/(p-1)}n^{-0.9\varepsilon}`$. Since $`\frac1{p-1}=\frac\varepsilon{1-\varepsilon}`$,
```math
\gamma_i\le D_{s-1}^{1/(p-1)}n^{-0.9\varepsilon}\le n^{-0.9\varepsilon+\varepsilon^4/(1-\varepsilon)}.\tag{2}
```
The exponent is negative, in fact less than $`-\varepsilon^2`$, because $`\varepsilon+\varepsilon^3/(1-\varepsilon)\le\frac34\lt0.9`$ for $`\varepsilon\le\frac12`$. So $`s\gamma_i\le\frac18`$ for large $`n`$.

We construct for $`j=0,1,\dots,s`$ a family $`\mathcal V_j`$ of disjoint subsets of $`V(G_0)`$, called the *regions* of round $`j`$. We start with $`\mathcal V_0=\{V(G_0)\}`$. In round $`j\ge1`$ each $`V\in\mathcal V_{j-1}`$ is processed as follows. In the process *cuts* are made. A cut $`c`$ that is made in round $`i`$ belongs to a set $`U_c\subseteq V(G_0)`$, and it determines disjoint subsets
```math
X_c,\ S_c(0),\ U_c^-,\ U_c^+\quad\text{with union }U_c,\qquad S_c(k)\ (0\le k\le s-i),\qquad P_c(k)\ (1\le k\le s-i),
```
where $`S_c(k)`$ and $`P_c(k)`$ for $`k\ge1`$ are subsets of $`U_c^-\cup U_c^+`$. Every vertex of $`U_c\setminus X_c`$ has a depth with respect to $`c`$. Vertices in the sets $`X_c`$ are deleted.

A cut from round $`i`$ is used in round $`j\ge i`$ through the sets $`S_c(j-i)`$ and, if $`j>i`$, $`P_c(j-i)`$. At each moment let the *front* $`\Phi_j`$ be the union of the sets $`S_c(j-i(c))`$ and let the *slab* $`\Lambda_j`$ be the union of the sets $`P_c(j-i(c))`$. Here $`i(c)`$ is the round of $`c`$. The first union is over all cuts $`c`$ made so far with $`i(c)\le j`$, and the second one is over those with $`i(c)\lt j`$.

**Processing a region** $`V\in\mathcal V_{j-1}`$ in round $`j`$.

1. Let $`V'=V\setminus(\Phi_j\cup\Lambda_j)`$, with $`\Phi_j`$ and $`\Lambda_j`$ taken at the beginning of round $`j`$.
2. Start with the set $`V'`$. As long as there is a set $`U`$ with $`\nu_j(U)>K`$, make a cut $`c`$ with $`U_c=U`$ and replace $`U`$ by the two sets $`U_c^-`$ and $`U_c^+`$. The measure $`\nu_j`$ and the cut are described below. The sets with $`\nu_j(U)\le K`$ that remain are put into $`\mathcal V_j`$. Empty sets are discarded.

The sets that occur in step 2 form a binary tree, the *cut tree* of $`V`$. Its root is $`V'`$, its inner nodes are the sets $`U_c`$, and its leaves are the regions of round $`j`$ inside $`V`$. A set that is not changed in a round is a region of two rounds. We treat regions of different rounds as different objects, even if they are equal as sets.

**The measures.** For $`i\le j`$ let
```math
\lambda_{ij}=4^{-(j-i)}\frac{D_i}{D_j},\qquad\eta_{ij}=4^{1-(j-i)} .
```
For a set $`U`$ in the cut tree of $`V\in\mathcal V_{i-1}`$ let $`E_i(U)`$ be the number of edges of $`G_0`$ between $`U`$ and $`V\cap\Phi_i`$, at the time when $`U`$ arises (after the cut that creates $`U`$). Note that $`U\cap\Phi_i=\emptyset`$. Let
```math
\nu_i(U)=\sum_{j=i}^s\lambda_{ij}\left(\frac{D_j|U|}n+\frac{M_U(\tau_j)}n\right)+\frac{E_i(U)}m
+\sum_{j=i+1}^s\left(\lambda_{ij}\sum_{v\in U\cap\Phi_j}\frac{d_v}m+\eta_{ij}\frac{|U\cap\Phi_j|}m\right),
```
again with the fronts at the time when $`U`$ arises. For fixed fronts this is a measure on $`U`$. Cuts that are made later in other sets do not change $`\nu_i(U)`$. They add only vertices outside $`U`$ to the fronts, and those that they add to $`V\cap\Phi_i`$ are separated from $`U`$ by an earlier cut in the same tree, so they are not adjacent to $`U`$ by Lemma 2(b). So $`\nu_i(U)`$ and $`E_i(U)`$ keep their values until $`U`$ is cut or, if $`U`$ is a region of round $`i`$, until the end of round $`i`$. For $`i=0`$ and $`U=V(G_0)`$ we use the same formula with $`E_0=0`$. There are no cuts then, so $`\nu_0(V(G_0))\le\sum_{j\ge0}2\cdot4^{-j}\le3`$, where $`M(\tau_0)`$ is read as $`0`$.

A single vertex $`v`$ has $`\nu_i(v)\le10`$, because $`D_j\le n`$, $`d_v\le m`$, $`m^{p'}=n`$ and $`\lambda_{ij}\le4^{-(j-i)}`$.

**The cut.** Let $`U`$ be a set in round $`i`$ with $`\nu_i(U)>K`$, where $`K\ge10A_0`$. By (P) there are intervals $`I_v`$ for $`F=G[U]`$ and $`\nu=\nu_i`$. Let $`t=s-i`$, and let $`\gamma=\gamma_i`$ if $`i\lt s`$. (If $`i=s`$, then $`t=0`$ and $`\gamma`$ is irrelevant.) Let $`p_k=20(\frac32)^k`$. Then $`3\sum_{k\ge0}1/p_k+\frac25\lt1`$. So by Lemma 2(d) and Markov's inequality there is $`\theta`$ with the following properties for $`0\le k\le s-i`$.

* (C1) $`|S_\theta(k)|\le4Ap_k|U|^{1-\varepsilon}`$.
* (C2) The sum of $`d_v`$ over all $`v\in S_\theta(k)`$ with $`d_v\lt\tau_{i+k}`$ is at most $`4Ap_kM_U(\tau_{i+k})^{1-\varepsilon}`$.
* (C3) At most $`4Ap_kN_U(\tau_{i+k})^{1-\varepsilon}`$ vertices $`v\in S_\theta(k)`$ have $`d_v\ge\tau_{i+k}`$.
* (C4) If $`i\lt s`$, then $`\sum_{k\ge1}|P_\theta(k)|\le20s\gamma_i|U|`$ and $`|X_\theta|\le5(4s+2)A^p\gamma_i^{1-p}`$. If $`i=s`$, then $`X_\theta=\emptyset`$ and there are no sets $`P_\theta(k)`$.

Let $`X_c`$ consist of $`X_\theta`$ and the vertices in (C3) for all $`k`$. Let $`S_c(k)=S_\theta(k)\setminus X_c`$, $`P_c(k)=P_\theta(k)\setminus X_c`$ and $`U_c^\pm=U^\pm\setminus X_c`$, and keep the depths. This is the cut $`c`$. By construction
```math
d_v\lt\tau_j\quad\text{for all }v\in\Phi_j .\tag{3}
```

**Growth of the measure.** There is a constant $`C_1`$ that does not depend on $`K`$ such that for every cut $`c`$ in round $`i`$ with $`\nu=\nu_i(U_c)`$
```math
\nu_i(U_c^-)+\nu_i(U_c^+)\le\nu+C_1\nu^{1-\varepsilon},\qquad\nu_i(U_c^\pm)\le(1-\sigma)\nu+C_1\nu^{1-\varepsilon} .\tag{4}
```
By Lemma 2(a), this holds without the terms $`C_1\nu^{1-\varepsilon}`$ if the fronts are not changed. The cut adds $`S_c(j-i)`$ to $`\Phi_j`$ for $`i\le j\le s`$. Let $`U=U_c`$. By (C2), $`E_i`$ grows by at most $`4Ap_0M_U(\tau_i)^{1-\varepsilon}`$ for both sets together, and $`M_U(\tau_i)/n\le\nu`$ because $`\lambda_{ii}=1`$. Since $`m=n^{1-\varepsilon}`$, $`E_i/m`$ grows by at most $`4Ap_0\nu^{1-\varepsilon}`$. For $`j=i+k`$ with $`k\ge1`$ we have $`\lambda_{ij}M_U(\tau_j)/n\le\nu`$, and by (C2) and (1) the terms with $`d_v`$ grow in total by at most
```math
\lambda_{ij}\cdot4Ap_k\left(\frac{M_U(\tau_j)}n\right)^{1-\varepsilon}\le4Ap_k\lambda_{ij}^\varepsilon\nu^{1-\varepsilon}\le80A\bigl(\tfrac3{32}\bigr)^k\nu^{1-\varepsilon}.
```
By (C1) the terms with $`\eta_{ij}`$ grow in total by at most $`4^{1-k}\cdot4Ap_k(|U|/n)^{1-\varepsilon}\le320A(\frac38)^k\nu^{1-\varepsilon}`$, because $`|U|/n\le D_i|U|/n\le\nu`$. Sum over $`k`$. This proves (4). We take $`K\ge(2C_1/\sigma)^p`$. Then (4) gives
```math
\nu_i(U_c^\pm)\le\bigl(1-\tfrac\sigma2\bigr)\nu_i(U_c).\tag{5}
```
So step 2 ends after finitely many cuts.

## 4. The tree-partition

Let $`X`$ be the union of $`X_0`$ and all sets $`X_c`$. A vertex of a region $`V`$ that is in $`\Phi_j\cup\Lambda_j`$ at the beginning of round $`j`$, or in a set $`S_c(0)`$ of a cut of round $`j`$, is in no set that is cut later. So it is not in $`X`$. We first describe which vertices of a region can be adjacent to earlier cuts.

**Lemma 5.** Let $`V\in\mathcal V_j`$ and let $`c`$ be a cut from round $`i\le j`$ with $`V\cap U_c\ne\emptyset`$. Then $`V\subseteq U_c`$, and all vertices of $`V`$ have depth more than $`2(j-i)`$ with respect to $`c`$.

*Proof.* The sets in the cut trees of all rounds form a laminar family. The region $`V`$ is contained in some leaf of a cut tree of round $`i`$. This leaf meets $`U_c`$, and $`U_c`$ is an inner node of the same tree. So the leaf is contained in $`U_c^-`$ or $`U_c^+`$. So all vertices of $`V`$ have depth at least $`1`$. In every round $`j'`$ with $`i\lt j'\le j`$ the vertices in $`S_c(j'-i)`$ and $`P_c(j'-i)`$, which are those of depth $`2(j'-i)`$ and $`2(j'-i)-1`$, were removed in step 1. ∎

**Bags.** For $`1\le j\le s`$ and $`V\in\mathcal V_{j-1}`$ let $`\Phi_j(V)=V\cap\Phi_j`$ at the end of round $`j`$. So $`\Phi_j(V)`$ consists of the part of $`V`$ in the front at the beginning of round $`j`$ and of the sets $`S_c(0)`$ of the cuts $`c`$ made in $`V`$ in round $`j`$. Let $`\Lambda_j(V)=(V\cap\Lambda_j)\setminus\Phi_j(V)`$. By Lemma 3 there is a set $`Y(V)\subseteq\Lambda_j(V)`$ of at most $`C|\Lambda_j(V)|m^{-\varepsilon}`$ vertices such that the components of $`G[\Lambda_j(V)\setminus Y(V)]`$ have at most $`m`$ vertices. Let
```math
\beta(V)=\Phi_j(V)\cup Y(V)\cup\bigl(V\cap N(\beta(V^*))\bigr),
```
where $`V^*\in\mathcal V_{j-2}`$ is the region that contains $`V`$ if $`j\ge2`$, and the last set is empty if $`j=1`$. Here $`N(\cdot)`$ is the set of neighbours in $`G-X`$.

For $`W\in\mathcal V_s`$ let $`W^*\in\mathcal V_{s-1}`$ be the region that contains it, let $`Y(W)\subseteq W`$ be a set of at most $`C|W|m^{-\varepsilon}`$ vertices from Lemma 3 such that the components of $`G[W\setminus Y(W)]`$ have at most $`m`$ vertices, and let $`\beta(W)=Y(W)\cup(W\cap N(\beta(W^*)))`$.

**Lemma 6.** Let $`1\le j\le s`$, let $`V\in\mathcal V_{j-1}`$, and let $`W\in\mathcal V_j`$ with $`W\subseteq V`$.

* (a) $`\beta(V)\subseteq\Phi_j\cup\Lambda_j`$, so $`\beta(V)`$ is disjoint from the regions of round $`j`$.
* (b) No vertex of $`W`$ is adjacent to a vertex of $`\Lambda_j(V)`$. If $`uv`$ is an edge with $`u\in W`$ and $`v\in\Phi_j(V)`$, and if $`j\lt s`$, then $`u\in\Phi_{j+1}\cup\Lambda_{j+1}`$.
* (c) Every neighbour of $`W`$ in $`G-X`$ outside $`W`$ is in $`\Phi_j(V)`$.

*Proof.* We use induction on $`j`$. (a) This is clear for $`j=1`$. For $`j\ge2`$ we have to show that $`V\cap N(\beta(V^*))\subseteq\Phi_j\cup\Lambda_j`$. This follows from (a) and (b) for $`j-1`$, applied to $`V^*`$ and $`V`$.

(b) Let $`u\in W`$ and let $`v\in V`$ be adjacent to $`u`$. Let $`v\in\Lambda_j`$. Then $`v\in P_c(j-i)`$ for a cut $`c`$ from a round $`i\lt j`$. Since $`v\in V\cap U_c`$, Lemma 5 gives $`W\subseteq V\subseteq U_c`$, and $`u`$ has depth more than $`2(j-i)`$ with respect to $`c`$. This contradicts Lemma 2(c).

Let $`v\in\Phi_j(V)`$ and $`j\lt s`$. Then $`v\in S_c(j-i)`$ for a cut $`c`$ from a round $`i\le j`$. We claim that $`W\subseteq U_c`$. If $`i\lt j`$, this follows from Lemma 5 as before. Let $`i=j`$. Then $`U_c`$ and $`W`$ are nodes of the cut tree of $`V`$. If $`W\not\subseteq U_c`$, then they are disjoint, because $`W`$ is a leaf. So there is a cut $`c'`$ in this tree such that $`U_c`$ and $`W`$ are contained in different sets $`U_{c'}^\pm`$. By Lemma 2(b), $`u`$ and $`v`$ are not adjacent, a contradiction. So $`W\subseteq U_c`$ in both cases. By Lemma 5, $`u`$ has depth more than $`2(j-i)`$ with respect to $`c`$, and by Lemma 2(c) it has depth at most $`2(j-i)+2`$. So $`u\in P_c(j+1-i)\cup S_c(j+1-i)\subseteq\Lambda_{j+1}\cup\Phi_{j+1}`$.

(c) Let $`v\notin X\cup W`$ be adjacent to $`u\in W`$. Suppose first that $`v\notin V`$. Then $`j\ge2`$, and (c) for $`j-1`$ gives $`v\in\Phi_{j-1}(V^*)`$. By (b) for $`j-1`$ we have $`u\in\Phi_j\cup\Lambda_j`$. These sets were removed from $`V`$ in step 1 (the cuts of round $`j-1`$ or earlier are all made before round $`j`$), a contradiction to $`u\in W`$. So $`v\in V`$. By the construction, every vertex of $`V`$ outside $`X`$ is in $`\Phi_j(V)`$, in $`\Lambda_j(V)`$ or in a region of round $`j`$ inside $`V`$. By (b), $`v\notin\Lambda_j(V)`$. If $`v`$ is in another region of round $`j`$ inside $`V`$, then some cut separates the two regions, which contradicts Lemma 2(b). So $`v\in\Phi_j(V)`$. ∎

**The tree.** The nodes are the regions of the rounds $`0,\dots,s`$ with bags $`\beta(V)`$ and one node for each component $`Q`$ of a graph $`G[\Lambda_j(V)\setminus\beta(V)]`$ with $`V\in\mathcal V_{j-1}`$, $`1\le j\le s`$, or $`G[W\setminus\beta(W)]`$ with $`W\in\mathcal V_s`$. The bag of the latter node is $`V(Q)`$. The parent of a region $`V\in\mathcal V_j`$ with $`j\ge1`$ is the region of round $`j-1`$ that contains it, and the parent of $`Q`$ is the region $`V`$ or $`W`$ from which it comes. The root is the region $`V(G_0)`$ of round $`0`$. Bags may be empty.

**Lemma 7.** This is a tree-partition of $`G-X`$, and the bags of the nodes $`Q`$ have at most $`m`$ vertices.

*Proof.* The last statement holds because $`Y(V)\subseteq\beta(V)`$. Let $`V\in\mathcal V_{j-1}`$ with $`j\le s`$. Up to vertices of $`X`$, the set $`V`$ is the disjoint union of $`\beta(V)`$, the bags of the components $`Q`$ that come from $`V`$, and the regions of round $`j`$ inside $`V`$, by Lemma 6(a). So the bags partition $`V(G)\setminus X`$.

Let $`uv`$ be an edge of $`G-X`$. Let $`V`$ be the region of the latest round that contains both ends. (The region $`V(G_0)`$ of round $`0`$ contains them, and the regions of one round are disjoint.) If $`V\in\mathcal V_s`$, then $`u`$ and $`v`$ are in $`\beta(V)`$ or in components that come from $`V`$. Since different components are not adjacent, the edge is allowed. Let $`V\in\mathcal V_{j-1}`$ with $`j\le s`$. If neither end is in a region of round $`j`$, then the ends are in $`\beta(V)`$ or in components from $`V`$, and the edge is allowed as before. Let $`u\in W\in\mathcal V_j`$. By the choice of $`V`$, $`v\notin W`$. By Lemma 6(c), $`v\in\Phi_j(V)\subseteq\beta(V)`$. So $`u\in W\cap N(\beta(V))\subseteq\beta(W)`$, and $`W`$ is a child of $`V`$. ∎

## 5. Counting

**Lemma 8.** If $`K`$ is large enough, then the following holds for every region $`V\in\mathcal V_{i-1}`$ with $`1\le i\le s`$. Let $`\nu=\nu_i(V')`$, where $`V'`$ is the root of the cut tree of $`V`$.

* (a) The number of cuts in the tree is at most $`\nu`$.
* (b) For every measure $`\mu`$ on $`V'`$, the sum of $`\mu(U_c)^{1-\varepsilon}`$ over all cuts $`c`$ in the tree is at most $`C\nu^\varepsilon\mu(V')^{1-\varepsilon}`$.
* (c) The sum of $`|U_c|`$ over all cuts $`c`$ in the tree is at most $`C(1+\log(1+\nu))|V'|`$.

*Proof.* Let $`1+\delta=(\frac\sigma2)^{1-\varepsilon}+(1-\frac\sigma2)^{1-\varepsilon}`$. Then $`\delta>0`$. If $`x_1,x_2\ge\frac\sigma2x`$ and $`x_1+x_2\ge x>0`$, then $`x_1^{1-\varepsilon}+x_2^{1-\varepsilon}\ge(1+\delta)x^{1-\varepsilon}`$. To see this, decrease $`x_1`$ and $`x_2`$ until the sum is $`x`$ and use that $`y\mapsto y^{1-\varepsilon}+(x-y)^{1-\varepsilon}`$ is concave. Let $`\kappa=2C_1/\delta`$, $`g(x)=2x-\kappa x^{1-\varepsilon}`$ and $`K_1=\frac\sigma2K`$. Let $`K`$ be so large that $`\kappa K_1^{-\varepsilon}\le1`$. Then $`g(x)\ge x`$ for $`x\ge K_1`$, and $`g`$ is increasing there.

Claim. If $`T`$ is the subtree of the cut tree below some node with set $`U`$, if $`x\ge\max\{\nu_i(U),K_1\}`$ and if $`\mathcal A`$ is a set of pairwise disjoint inner nodes of $`T`$, then $`\sum_{U_c\in\mathcal A}\nu_i(U_c)\le g(x)`$.

We use induction on the size of $`T`$. We may assume that $`x=\max\{\nu_i(U),K_1\}`$. If $`\mathcal A`$ is empty, the claim holds because $`g(x)\ge0`$. If $`\mathcal A=\{U\}`$, it holds because $`g(x)\ge x`$. Otherwise $`U`$ is an inner node, so $`x=\nu_i(U)>K`$, and $`\mathcal A`$ is divided among the subtrees at $`U^-`$ and $`U^+`$. By (4) and (5), there are $`x_1\ge\nu_i(U^-)`$ and $`x_2\ge\nu_i(U^+)`$ in $`[\frac\sigma2x,(1-\frac\sigma2)x]`$ with $`x\le x_1+x_2\le x+C_1x^{1-\varepsilon}`$. Indeed, if the sum of the two measures is less than $`x`$, we increase them until the sum is $`x`$ and neither is larger than $`(1-\frac\sigma2)x`$. In all cases a number that is at most $`(1-\frac\sigma2)x`$ leaves at least $`\frac\sigma2x`$ for the other one. Then $`x_1,x_2\ge K_1`$. By induction the sum is at most
```math
g(x_1)+g(x_2)\le2x+2C_1x^{1-\varepsilon}-\kappa(1+\delta)x^{1-\varepsilon}=g(x).
```
This proves the claim. So every set of pairwise disjoint inner nodes of the cut tree has total measure at most $`2\nu`$ if $`\nu>K`$, and there are no inner nodes if $`\nu\le K`$.

For $`a\ge0`$ let $`\mathcal C_a`$ be the set of cuts with $`2^aK\lt\nu_i(U_c)\le2^{a+1}K`$. Let $`h`$ be an integer with $`(1-\frac\sigma2)^h\lt\frac12`$. By (5), a chain of nested sets in $`\mathcal C_a`$ has at most $`h`$ members. So $`\mathcal C_a`$ is the union of at most $`h`$ families of pairwise disjoint sets. Each of them has at most $`2\nu/(2^aK)`$ members by the claim. So the number of cuts is at most $`\sum_a2h\nu/(2^aK)\le4h\nu/K`$, which is at most $`\nu`$ if $`K\ge4h`$. This is (a). For each of the families Hölder's inequality bounds the sum of $`\mu(U_c)^{1-\varepsilon}`$ by $`(2\nu/(2^aK))^\varepsilon\mu(V')^{1-\varepsilon}`$. Sum over the families and over $`a`$ to get (b). For (c), the families for one $`a`$ contribute at most $`h|V'|`$, and $`\mathcal C_a`$ is empty if $`2^aK\ge2\nu`$. ∎

**From one round to the next.** For $`V\in\mathcal V_{i-1}`$, $`1\le i\le s`$,
```math
\nu_i(V')\le4\frac{D_i}{D_{i-1}}\nu_{i-1}(V)\le4K\frac{D_i}{D_{i-1}} .\tag{6}
```
To see this, compare the formulas. The factors $`\lambda_{ij}/\lambda_{i-1,j}`$ for $`j\ge i`$ are $`4D_i/D_{i-1}`$ and the factors $`\eta_{ij}/\eta_{i-1,j}`$ are $`4`$. The number of edges between $`V'`$ and $`V\cap\Phi_i`$ is at most the sum of $`d_v`$ over $`v\in V\cap\Phi_i`$. So $`E_i(V')/m`$ is at most the term with $`d_v`$ for $`j=i`$ in $`\nu_{i-1}(V)`$ divided by $`\lambda_{i-1,i}`$. This also holds for $`i=1`$, where there are no fronts. For the second inequality note that $`\nu_{i-1}(V)\le K`$, where we take $`K\ge3`$.

**The number of cuts.** Let $`q_i`$ be the sum of $`\nu_i(V')`$ over all $`V\in\mathcal V_{i-1}`$. By Lemma 8(a), at most $`q_i`$ cuts are made in round $`i`$. For every measure $`\mu`$ on $`V(G_0)`$, Lemma 8(b) and Hölder's inequality give
```math
\sum_{c\text{ in round }i}\mu(U_c)^{1-\varepsilon}\le C\sum_{V\in\mathcal V_{i-1}}\nu_i(V')^\varepsilon\mu(V')^{1-\varepsilon}\le Cq_i^\varepsilon\mu(V(G_0))^{1-\varepsilon} .\tag{7}
```

**Lemma 9.** There is a constant $`B`$ with $`q_i\le BD_i`$ for $`1\le i\le s`$.

*Proof.* We use induction on $`i`$. At the beginning of round $`i`$ the front $`\Phi_j`$ with $`j\ge i`$ consists of the sets $`S_c(j-i')`$ of cuts $`c`$ from rounds $`i'\lt i`$. By (C2), (3), (7) and $`M_{V(G_0)}(\tau_j)\le nD_j`$, the cuts from round $`i'`$ contribute at most
```math
\sum_c4Ap_{j-i'}M_{U_c}(\tau_j)^{1-\varepsilon}\le Cp_{j-i'}q_{i'}^\varepsilon(nD_j)^{1-\varepsilon}
```
to the sum of $`d_v`$ over $`\Phi_j`$. By (C1) and (7) they contribute at most $`Cp_{j-i'}q_{i'}^\varepsilon n^{1-\varepsilon}`$ to $`|\Phi_j|`$. The terms of $`\nu_i`$ with $`|U|`$ and $`M_U`$ contribute at most $`\sum_{j\ge i}2\lambda_{ij}D_j\le3D_i`$ to $`q_i`$. As in the proof of (6), $`E_i(V')`$ is at most the sum of $`d_v`$ over $`V\cap\Phi_i`$. With $`q_{i'}\le BD_{i'}`$ we get
```math
q_i\le3D_i+CB^\varepsilon\sum_{1\le i'\lt i\le j\le s}\left(\frac32\right)^{j-i'}\left(\lambda_{ij}D_{i'}^\varepsilon D_j^{1-\varepsilon}+\eta_{ij}D_{i'}^\varepsilon\right),
```
where the sum is over $`i'`$ and $`j`$. By (1), $`\lambda_{ij}D_{i'}^\varepsilon D_j^{1-\varepsilon}=4^{-(j-i)}D_i(D_{i'}/D_j)^\varepsilon\le4^{-(j-i)}16^{-(j-i')}D_i`$ and $`\eta_{ij}D_{i'}^\varepsilon\le4\cdot4^{-(j-i)}16^{-(i-i')}D_i^\varepsilon`$. So the terms are at most $`5(\frac38)^{j-i}(\frac3{32})^{i-i'}D_i`$, and the sum is at most $`CD_i`$. Hence $`q_i\le(3+CB^\varepsilon)D_i\le BD_i`$ if $`B`$ is large. ∎

**The deleted vertices.** We have $`|X_0|\le e_0m`$. By (C4) and Lemma 9, the sets $`X_\theta`$ of all cuts have together at most
```math
\sum_{i=1}^{s-1}BD_i\cdot5(4s+2)A^p\,D_i^{-1}n^{0.9\varepsilon(p-1)}\le Cs^2n^{0.9(1-\varepsilon)}\le m
```
vertices for large $`n`$. By (C3), (7), Lemma 9, (1) and Lemma 4, the number of other vertices in the sets $`X_c`$ is at most
```math
\sum_{i\le j}\ \sum_{c\text{ in round }i}4Ap_{j-i}N_{U_c}(\tau_j)^{1-\varepsilon}\le C\sum_{i\le j}\left(\frac32\right)^{j-i}D_i^\varepsilon N(\tau_j)^{1-\varepsilon}\le C\sum_jD_j^\varepsilon N(\tau_j)^{1-\varepsilon}\sum_{i\le j}\left(\frac3{32}\right)^{j-i}\le Cm .
```
So $`|X|\le Cm`$.

**The bags.** Let $`V\in\mathcal V_{i-1}`$ with $`1\le i\le s`$. Then $`\nu_{i-1}(V)\le K`$. The parts of $`\beta(V)`$ are bounded as follows.

* The part of $`\Phi_i(V)`$ in the front at the beginning of round $`i`$ has at most $`Km`$ vertices, because $`\eta_{i-1,i}=1`$. (For $`i=1`$ it is empty.)
* The cuts $`c`$ made in $`V`$ in round $`i`$ have by (C1) and Lemma 8(b) together at most $`C\nu_i(V')^\varepsilon|V'|^{1-\varepsilon}`$ vertices in the sets $`S_c(0)`$. Since $`\lambda_{i-1,i-1}=1`$, we have $`D_{i-1}|V|/n\le\nu_{i-1}(V)\le K`$. With (6) and $`D_i^\varepsilon=L^\varepsilon D_{i-1}`$ the bound is at most
```math
C\left(\frac{4KD_i}{D_{i-1}}\right)^\varepsilon\left(\frac{Kn}{D_{i-1}}\right)^{1-\varepsilon}\le C\frac{D_i^\varepsilon}{D_{i-1}}m\le Cm .
```
* By (C4), Lemma 8(c) and (6), all sets $`P_c(k)`$ of all cuts of round $`i'\le s-1`$ have together at most $`20s\gamma_{i'}\cdot C(\log n)n`$ vertices. By (2), the sets $`\Lambda_i`$ have at most $`n^{1-\varepsilon^2}`$ vertices for large $`n`$. So $`|Y(V)|\le Cn^{1-\varepsilon^2}m^{-\varepsilon}=Cn^{1-\varepsilon}`$.
* Let $`i\ge2`$. By Lemma 6(c), every edge between $`V`$ and $`\beta(V^*)`$ has an end in $`\Phi_{i-1}(V^*)`$. The number of these edges is at most $`E_{i-1}(V)\le Km`$. So $`|V\cap N(\beta(V^*))|\le Km`$.

Finally let $`W\in\mathcal V_s`$. Then $`\nu_s(W)\le K`$, so $`|W|\le Kn/D_s=Kn^{1-\varepsilon^2}`$ and $`E_s(W)\le Km`$. As before, $`|\beta(W)|\le C|W|m^{-\varepsilon}+Km\le Cm`$. By Lemma 7, all other bags have at most $`m`$ vertices. This proves Theorem 2. ∎

## Remarks

1. **Nearest neighbours.** Let $`S`$ be a finite set of more than $`k`$ points in $`\mathbb R^d`$. Join $`x,y\in S`$ if $`y`$ is one of the $`k`$ nearest points of $`x`$, with ties broken in some way, or the other way round. This graph is contained in $`H\boxtimes K_m`$ for an apex-forest $`H`$ and some $`m\le c(d,k)|S|^{1-1/d}`$. Indeed, let $`B_x`$ be the closed ball around $`x`$ whose radius is the distance to the $`k`$-th nearest point. Adjacent points have intersecting balls. If a point $`z`$ is in the interior of $`B_x`$ for all $`x\in S'`$, divide the space into $`C_d`$ cones with apex $`z`$ in which any two rays form an angle less than $`60^\circ`$. Let $`x`$ be a point of $`S'\setminus\{z\}`$ in one of the cones with maximal distance from $`z`$. Every other point of $`S'\setminus\{z\}`$ in this cone is closer to $`x`$ than $`z`$ is, so it is in the interior of $`B_x`$. There are fewer than $`k`$ such points. So the ply is at most $`C_dk+1`$, and Theorem 1 applies.
2. **An apex is needed for** $`d=2`$. Planar graphs are touching graphs of discs, and for them $`H`$ cannot always be a forest, as explained in the [first source on minor-closed classes](https://arxiv.org/pdf/2212.08739#page=4). We do not consider this question for $`d\ge3`$.
3. **Other classes.** Theorem 2 applies to every hereditary class with a linear bound on the number of edges and property (P). For $`p=2`$ this includes all proper minor-closed classes, by Lemma 1 of the [earlier proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/PROOF.md). We do not know whether every hereditary class with separators of order $`O(n^{1-\epsilon})`$ has it, and the general Open Problem 6 of Dvořák and Wood is not answered here.
