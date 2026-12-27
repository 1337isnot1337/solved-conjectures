# Minor-closed classes in blowups of apex-forests

Claude and Cinna Davis · 27 December 2026 · [Result page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/README.md) · [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/apex-forest-blowups/REVIEW.md)

Graphs are finite and simple. A graph $`G`$ is contained in $`H\boxtimes K_m`$ exactly when its vertices can be mapped to $`V(H)`$ so that at most $`m`$ vertices go to each vertex of $`H`$ and the ends of each edge go to equal or adjacent vertices. An *apex-forest* is a graph that becomes a forest when some vertex is deleted. Its treewidth is at most two.

For a proper minor-closed class $`\mathcal G`$ let $`f(\mathcal G)`$ be the least $`k`$ for which there is a constant $`c`$ such that every $`n`$-vertex graph in $`\mathcal G`$ is contained in $`H\boxtimes K_m`$ for some graph $`H`$ of treewidth at most $`k`$ and some $`m\le c\sqrt n`$. [Distel, Dujmović, Eppstein, Hickingbotham, Joret, Micek, Morin, Seweryn and Wood](https://arxiv.org/pdf/2212.08739#page=14) ask to determine $`f(\mathcal G)`$, note that $`f(\mathcal G)\le2`$ is possible for every class, and ask whether every $`n`$-vertex planar graph is contained in $`H\boxtimes K_{O(\sqrt n)}`$ for some apex-forest $`H`$.

**Theorem 1.** For every proper minor-closed class $`\mathcal G`$ there is a constant $`c`$ such that every $`n`$-vertex graph in $`\mathcal G`$ is contained in $`H\boxtimes K_m`$ for some apex-forest $`H`$ and some $`m\le c\sqrt n`$.

**Corollary.** $`f(\mathcal G)\le2`$ for every proper minor-closed class $`\mathcal G`$, and $`f(\mathcal G)=2`$ if and only if $`\mathcal G`$ has unbounded treewidth.

The corollary follows because $`f(\mathcal G)\le1`$ if and only if $`\mathcal G`$ has bounded treewidth, by [Proposition 1 of the same paper](https://arxiv.org/pdf/2212.08739#page=4). The corollary also answers [Question 6.2 of a December 2026 paper](https://arxiv.org/pdf/2612.21399#page=15), which asks for $`f\le2`$ for graphs without a $`K_t`$ minor.

A *tree-partition* of a graph is a partition of its vertices into sets, called bags, that are indexed by the nodes of a tree, such that the ends of each edge are in the same bag or in bags of adjacent nodes. Its *width* is the size of a largest bag. Theorem 1 is equivalent to the following statement. The set $`X`$ goes to the apex of $`H`$.

**Theorem 2.** For every proper minor-closed class $`\mathcal G`$ there is a constant $`c`$ such that every $`n`$-vertex graph $`G\in\mathcal G`$ has a set $`X`$ of at most $`c\sqrt n`$ vertices for which $`G-X`$ has a tree-partition of width at most $`c\sqrt n`$.

**Idea.** Cut the graph into regions in rounds. After round $`j`$ the regions have $`O(n/D_j)`$ vertices, where $`D_j`$ grows doubly exponentially. The bag of a region in round $`j`$ contains the vertices on the new cuts. The next bags must contain all neighbours of this bag. So a cut must move by one step in every later round, and vertices of high degree near a cut are a problem. We deal with this in three ways. Each cut is made together with a sequence of parallel copies, one for each later round. Vertices of high degree that lie on a copy are deleted, where the degree threshold depends on the round in which the copy is used. All cuts are random, and all relevant costs are controlled by the Cauchy–Schwarz inequality. Lemma 4 shows that the thresholds can be chosen so that $`O(\sqrt n)`$ deletions suffice for all rounds together.

Fix $`\mathcal G`$. Constants $`A,A_0,e_0,C,K,B`$ depend only on $`\mathcal G`$, and $`C`$ may change from line to line. Every graph in $`\mathcal G`$ with $`m`$ vertices has at most $`e_0m/2`$ edges, where $`e_0\ge1`$. If $`n`$ is bounded by a constant, Theorem 2 holds with $`X=V(G)`$. So $`n`$ is assumed to be large.

## 1. One cut

For a measure $`\nu`$ on a finite set we write $`\nu(v)`$ for $`\nu(\{v\})`$. All measures are finite and nonnegative.

**Lemma 1.** There are constants $`A,A_0\ge1`$ such that the following holds. Let $`F\in\mathcal G`$ be nonempty and let $`\nu`$ be a measure on $`V(F)`$ with $`\nu(v)\lt\nu(V(F))/A_0`$ for every vertex $`v`$. Then there are closed intervals $`I_v\subseteq[0,1]`$ for $`v\in V(F)`$, possibly single points, such that

* (a) $`I_u\cap I_v\ne\emptyset`$ for every edge $`uv`$,
* (b) $`\sum_v|I_v|^2\le A^2`$,
* (c) $`\nu(\{v:0\in I_v\})\ge\frac1{16}\nu(V(F))`$ and $`\nu(\{v:1\in I_v\})\ge\frac1{16}\nu(V(F))`$.

*Proof for planar graphs.* By the Koebe–Andreev–Thurston theorem, $`F`$ is the contact graph of closed discs $`D_v`$ in the plane with disjoint interiors. Let $`\rho_v`$ be the radius of $`D_v`$. Let $`A_0=8`$, and let $`r`$ be the least radius of a closed disc that contains centres of total measure at least $`\nu(V(F))/8`$. Then $`r>0`$ because the centres are distinct. Scale and translate so that $`r=1`$ and such a disc has its centre at the origin. Let $`B(R)`$ be the closed disc of radius $`R`$ around the origin. It is covered by seven closed discs of radius $`R/2`$. A closed disc of radius $`\frac34`$ contains centres of measure less than $`\nu(V(F))/8`$, so $`B(\frac32)`$ contains centres of measure less than $`\frac78\nu(V(F))`$.

Let $`\varphi(x)=\min\{1,\max\{0,4x-5\}\}`$ and $`I_v=\{\varphi(|y|):y\in D_v\}`$. This is a closed interval, and (a) holds because adjacent discs have a common point. If the centre of $`D_v`$ is in $`B(1)`$, then $`0\in I_v`$. If it is outside $`B(\frac32)`$, then $`1\in I_v`$. This gives (c). For (b), let $`\rho'_v=\min\{\rho_v,1\}`$. Then $`|I_v|\le\min\{1,8\rho_v\}\le8\rho'_v`$. If $`|I_v|>0`$, then $`D_v`$ meets $`B(\frac32)`$ and contains a disc of radius $`\rho'_v`$ that lies in $`B(\frac72)`$. Comparing areas, the sum of $`\rho_v'^2`$ over these $`v`$ is at most $`\frac{49}4`$. So (b) holds with $`A=28`$. ∎

*Proof for general classes.* Let $`h\ge3`$ be such that $`K_h\notin\mathcal G`$. We only use that $`F`$ has no $`K_h`$ minor. Adding an edge between two components does not create such a minor, so let $`F`$ be connected. Let $`\nu(V(F))=1`$. For $`\omega:V(F)\to[0,\infty)`$ let $`d_\omega`$ be the shortest-path pseudometric in which an edge $`uv`$ has length $`\frac12(\omega(u)+\omega(v))`$. Constants $`c_1,c_2,\dots`$ depend only on $`h`$. We use two results.

* *Spreading weights* (Kelner, Lee, Price and Teng, [*Metric uniformization and spectral bounds for graphs*](https://arxiv.org/pdf/1008.3594), Theorem 2.4 with Corollaries 3.6 and 4.2, as in the proof of Theorem 5.1). Let $`F'`$ be a $`K_h`$-minor-free graph with $`m\ge c_1`$ vertices and let $`q=\lfloor m/4\rfloor`$. There is $`\omega:V(F')\to[0,\infty)`$ with $`\sum_v\omega(v)^2=1`$ such that for every set $`S`$ of $`q`$ vertices the average over $`(x,y)\in S^2`$ of the least $`\omega`$-weight of a path from $`x`$ to $`y`$, with both ends counted, is at least $`c_2>0`$.
* *Padded partitions* (Klein, Plotkin and Rao, in the form of [Theorem 2.1 of the same paper](https://arxiv.org/pdf/1008.3594#page=8)). There is $`c_3\ge1`$ such that for every connected $`K_h`$-minor-free graph $`F'`$, every shortest-path pseudometric $`d`$ on it and every $`\Delta>0`$ there is a partition of $`V(F')`$ into clusters of $`d`$-diameter at most $`\Delta`$ for which at least half of the vertices $`x`$ are *padded*: the ball $`\{y:d(x,y)\le\Delta/c_3\}`$ lies in the cluster of $`x`$. The source states this for graphs without a $`K_{h,h}`$ minor. This applies because $`K_{h,h}`$ has a $`K_h`$ minor.

To pass from the counting measure to $`\nu`$, let $`M`$ be an integer with $`M\ge100|V(F)|`$, and let $`F'`$ be the graph $`F`$ in which every vertex $`v`$ gets $`\lfloor M\nu(v)\rfloor`$ new neighbours of degree one, the *leaves* of $`v`$. It has no $`K_h`$ minor. The number of leaves is between $`0.99M`$ and $`M`$. So $`m=|V(F')|`$ satisfies $`0.99M\le m\le1.01M`$. Let $`M`$ be so large that $`m\ge c_1`$ and $`q\ge0.24M`$, and take $`\omega`$ as above.

Let $`Z\subseteq V(F)`$ with $`\nu(Z)\ge0.3`$. The vertices in $`Z`$ have at least $`0.3M-|V(F)|\ge0.29M\ge q`$ leaves. Let $`S`$ be a set of $`q`$ of them, and for $`x\in S`$ let $`v_x`$ be the vertex whose leaf is $`x`$. The least weight of a path from $`x`$ to $`y`$ is at most
```math
\omega(x)+\omega(y)+d_\omega(v_x,v_y)+\tfrac12\omega(v_x)+\tfrac12\omega(v_y).
```
The average of $`\omega(x)`$ over $`x\in S`$ is at most $`q^{-1/2}`$. The average of $`\omega(v_x)`$ over $`x\in S`$ is at most
```math
\frac1q\sum_{v\in V(F)}M\nu(v)\omega(v)\le\frac Mq\left(\sum_v\nu(v)^2\right)^{1/2}\le5A_0^{-1/2}.
```
So the average of $`d_\omega(v_x,v_y)`$ over $`S^2`$ is at least $`c_2-2q^{-1/2}-5A_0^{-1/2}`$. Fix $`A_0`$ and then $`M`$ so large that this is at least $`\frac12c_2`$. Put $`\Delta=\frac14c_2`$ and $`\delta=\Delta/c_3`$. We have shown that every subset of $`V(F)`$ of $`d_\omega`$-diameter at most $`\Delta`$ has measure less than $`0.3`$.

Apply the second result to $`F'`$ and the pseudometric that extends $`d_\omega`$ from $`F`$ to $`F'`$ by giving length $`0`$ to the edges at leaves. At least $`m/2-|V(F)|\ge0.48M`$ leaves are padded. If a leaf of $`v`$ is padded, then so is $`v`$. So the set $`\Pi`$ of padded vertices in $`V(F)`$ has $`\nu(\Pi)\ge0.48`$. Each cluster meets $`V(F)`$ in a set of measure less than $`0.3`$. Let $`W`$ be a union of clusters, added one at a time until $`\nu(W\cap\Pi)\ge\frac1{16}`$. Then $`\nu(W\cap\Pi)\lt\frac1{16}+0.3`$, so $`\nu(\Pi\setminus W)\ge0.48-0.3-\frac1{16}>\frac1{16}`$.

For $`v\in V(F)`$ let $`g(v)=\min\{\delta,d_\omega(v,V(F)\setminus W)\}`$. Then $`g=0`$ on $`V(F)\setminus W`$ and $`g=\delta`$ on $`W\cap\Pi`$. Both sets have measure at least $`\frac1{16}`$. Let $`I_v`$ be the image of $`[g(v)-\frac12\omega(v),g(v)+\frac12\omega(v)]`$ under the map $`x\mapsto\min\{1,\max\{0,x/\delta\}\}`$. For an edge $`uv`$ we have $`|g(u)-g(v)|\le\frac12(\omega(u)+\omega(v))`$, which gives (a). Also $`|I_v|\le\omega(v)/\delta`$, so (b) holds with $`A=1/\delta`$. Finally (c) holds because $`0\in I_v`$ if $`g(v)=0`$ and $`1\in I_v`$ if $`g(v)=\delta`$. ∎

**Parallel copies.** Let $`F,\nu,I_v`$ be as in Lemma 1. Let $`t\ge0`$ be an integer and let $`\gamma>0`$ with $`t\gamma\le\frac18`$. For $`\theta\in[\frac14,\frac34]`$ and $`-t\le k\le t`$ let $`\theta_k=\theta+k\gamma`$, which is in $`[\frac18,\frac78]`$. Let $`X_\theta`$ be the set of $`v`$ such that $`I_v`$ contains at least two of the points $`\theta_k`$. For $`v\in V(F)\setminus X_\theta`$ define the *depth* of $`v`$ and the sets $`S_\theta(k)`$ and $`P_\theta(k)`$ as follows.

* If $`\theta_k\in I_v`$ or $`\theta_{-k}\in I_v`$ with $`0\le k\le t`$, then $`v\in S_\theta(k)`$ and $`v`$ has depth $`2k`$.
* If $`I_v`$ is contained in the open interval $`(\theta_{k-1},\theta_k)`$ or $`(\theta_{-k},\theta_{-k+1})`$ with $`1\le k\le t`$, then $`v\in P_\theta(k)`$ and $`v`$ has depth $`2k-1`$.
* Otherwise $`I_v`$ is to the right of $`\theta_t`$ or to the left of $`\theta_{-t}`$, and $`v`$ has depth $`2t+1`$.

Let $`U^-`$ and $`U^+`$ be the sets of $`v\notin X_\theta\cup S_\theta(0)`$ such that $`I_v`$ is to the left and to the right of $`\theta`$, respectively. So $`V(F)`$ is the disjoint union of $`X_\theta,S_\theta(0),U^-,U^+`$.

**Lemma 2.**

* (a) $`\nu(U^-),\nu(U^+)\le\frac{15}{16}\nu(V(F))`$.
* (b) No vertex of $`U^-`$ is adjacent to a vertex of $`U^+`$.
* (c) Let $`uv`$ be an edge of $`F-X_\theta`$. If $`v\in S_\theta(k)`$, then $`u`$ has depth at most $`2k+2`$. If $`v\in P_\theta(k)`$, then $`u`$ has depth at most $`2k`$.
* (d) Let $`\theta`$ be uniformly distributed in $`[\frac14,\frac34]`$. For every $`w:V(F)\to[0,\infty)`$ and every $`k`$, the expectation of $`\sum_{v\in S_\theta(k)}w(v)`$ is at most $`4A(\sum_vw(v)^2)^{1/2}`$. The expectation of $`\sum_{k\ge1}|P_\theta(k)|`$ is at most $`4t\gamma|V(F)|`$. The expectation of $`|X_\theta|`$ is at most $`(4t+2)A^2/\gamma`$.

*Proof.* (a) If $`1\in I_v`$, then $`v\notin U^-`$. If $`0\in I_v`$, then $`v\notin U^+`$. Use Lemma 1(c).

(b) and (c) use Lemma 1(a). For (b) this is clear. For (c) let first $`v\in S_\theta(k)`$, where by symmetry $`\theta_k\in I_v`$. If $`k=t`$ there is nothing to prove, so let $`k\lt t`$. Since $`v\notin X_\theta`$, the points $`\theta_{-k-1}`$ and $`\theta_{k+1}`$ are not in $`I_v`$, so $`I_v\subseteq(\theta_{-k-1},\theta_{k+1})`$. So $`I_u`$ meets this open interval. Then $`I_u`$ is contained in it or contains one of its ends, and $`u`$ has depth at most $`2k+2`$. If $`v\in P_\theta(k)`$, then $`I_v\subseteq(\theta_{-k},\theta_k)`$, and in the same way $`u`$ has depth at most $`2k`$.

(d) The probability that $`\theta_k\in I_v`$ is at most $`2|I_v|`$. So the first expectation is at most $`\sum_v4|I_v|w(v)`$, and the Cauchy–Schwarz inequality and Lemma 1(b) give the bound. A given $`I_v`$ is contained in $`(\theta_{k-1},\theta_k)`$ with probability at most $`2\gamma`$, and there are $`2t`$ such intervals. If $`v\in X_\theta`$, then $`|I_v|\ge\gamma`$, and $`I_v`$ contains one of the $`2t+1`$ points $`\theta_k`$. So the last expectation is at most the sum of $`(4t+2)|I_v|`$ over all $`v`$ with $`|I_v|\ge\gamma`$, and $`|I_v|\le|I_v|^2/\gamma`$ for these $`v`$. ∎

**Lemma 3.** If $`F\in\mathcal G`$ has $`m`$ vertices and $`r\ge1`$, then there is a set $`Y`$ of at most $`Cm/\sqrt r`$ vertices such that every component of $`F-Y`$ has at most $`r`$ vertices.

*Proof.* This is a standard consequence of the separator theorem of [Alon, Seymour and Thomas](https://doi.org/10.1090/S0894-0347-1990-1065053-0). As long as there is a component with $`\mu>r`$ vertices, delete at most $`C\sqrt\mu`$ vertices of it so that all components of the rest have at most $`\frac23\mu`$ vertices. For $`a\ge0`$ consider the components with $`2^ar\lt\mu\le2^{a+1}r`$ that are cut in this process. Two of them are disjoint or one contains the other, and at most two of them form a chain. So there are at most $`2m/(2^ar)`$ of them, and they contribute at most $`2m(2^ar)^{-1}C(2^{a+1}r)^{1/2}`$ vertices. Sum over $`a`$. ∎

## 2. Rounds and degree thresholds

Let $`G\in\mathcal G`$ have $`n`$ vertices and let $`d_v`$ be the degree of $`v`$ in $`G`$. Let $`X_0`$ be the set of vertices with $`d_v>\sqrt n`$. Since $`\sum_vd_v\le e_0n`$, $`|X_0|\le e_0\sqrt n`$. Let $`G_0=G-X_0`$.

Let $`s\ge1`$ be the largest integer with $`16^{2^s-1}\le n^{1/4}`$, and let $`L=n^{1/(4(2^s-1))}`$. Then $`L\ge16`$. Since $`16^{2^{s+1}-1}>n^{1/4}`$ and $`2^{s+1}-1\le3(2^s-1)`$, also $`L\le16^3`$. Let
```math
D_j=L^{2^j-1}\qquad(0\le j\le s).
```
So $`D_0=1`$, $`D_s=n^{1/4}`$ and $`D_j=LD_{j-1}^2\ge16D_{j-1}`$ for $`j\ge1`$. In particular $`D_i/D_j\le16^{-(j-i)}`$ for $`i\le j`$, and $`D_{s-1}\le n^{1/8}`$. Note that $`s\le\log_2\log_2n`$.

For $`U\subseteq V(G_0)`$ and an integer $`\tau\ge1`$ let
```math
M_U(\tau)=\sum_{v\in U,\ d_v\lt\tau}d_v^2,\qquad N_U(\tau)=|\{v\in U:d_v\ge\tau\}|.
```
For $`1\le j\le s`$ let $`\tau_j`$ be the largest integer $`\tau\le\lfloor\sqrt n\rfloor+1`$ with $`M_{V(G_0)}(\tau)\le nD_j`$. It exists because $`M_{V(G_0)}(1)=0`$, and $`\tau_j\ge2`$ because $`M_{V(G_0)}(2)\le n`$. We write $`N(\tau)`$ for $`N_{V(G_0)}(\tau)`$.

**Lemma 4.** $`\sum_{j=1}^s\sqrt{D_jN(\tau_j)}\le8e_0\sqrt n`$.

*Proof.* If $`\tau_j=\lfloor\sqrt n\rfloor+1`$, then $`N(\tau_j)=0`$. Consider the other $`j`$. For them the choice of $`\tau_j`$ gives
```math
nD_j\lt M_{V(G_0)}(\tau_j+1)=\sum_{v\in V(G_0),\ d_v\le\tau_j}d_v^2 .\tag{1}
```
For integers $`a\ge0`$ let
```math
E_a=\frac1n\sum_{v\in V(G_0),\ d_v\ge1}d_v\min\left\{\frac{d_v}{2^a},\frac{2^a}{d_v}\right\}.
```
For each $`d\ge1`$ the sum of $`\min\{d2^{-a},2^ad^{-1}\}`$ over all integers $`a`$ is at most $`3`$, so $`\sum_aE_a\le3e_0`$.

Let $`2^a\le\tau_j\lt2^{a+1}`$. If $`1\le d\le\tau_j`$, then $`d^2\le4\cdot2^a\,d\min\{d2^{-a},2^ad^{-1}\}`$. This is clear for $`d\le2^a`$, and for $`2^a\lt d\lt2^{a+1}`$ it follows from $`d/2^a\lt4\cdot2^a/d`$. So (1) gives $`D_j\le4\cdot2^aE_a`$. Also
```math
N(\tau_j)\le\sum_{d_v\ge2^a}1=2^{-a}\sum_{d_v\ge2^a}d_v\frac{2^a}{d_v}\le2^{-a}nE_a .
```
So $`D_jN(\tau_j)\le nE_a\cdot D_j2^{-a}`$. For fixed $`a`$ the numbers $`D_j2^{-a}`$ grow at least by the factor $`16`$ from one $`j`$ to the next, and they are at most $`4E_a`$. So the sum of $`\sqrt{D_jN(\tau_j)}`$ over these $`j`$ is at most $`\sqrt{nE_a}\cdot\frac43\sqrt{4E_a}=\frac83\sqrt n\,E_a`$. Sum over $`a`$. ∎

## 3. Construction

For $`1\le i\le s-1`$ let $`\gamma_i=D_in^{-9/20}`$. Then $`\gamma_i\le n^{1/8-9/20}`$, so $`s\gamma_i\le\frac18`$ for large $`n`$.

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
\nu_i(U)=\sum_{j=i}^s\lambda_{ij}\left(\frac{D_j|U|}n+\frac{M_U(\tau_j)}n\right)+\frac{E_i(U)}{\sqrt n}
+\sum_{j=i+1}^s\left(\lambda_{ij}\sum_{v\in U\cap\Phi_j}\frac{d_v}{\sqrt n}+\eta_{ij}\frac{|U\cap\Phi_j|}{\sqrt n}\right),
```
again with the fronts at the time when $`U`$ arises. For fixed fronts this is a measure on $`U`$. Cuts that are made later in other sets do not change $`\nu_i(U)`$. They add only vertices outside $`U`$ to the fronts, and those that they add to $`V\cap\Phi_i`$ are separated from $`U`$ by an earlier cut in the same tree, so they are not adjacent to $`U`$ by Lemma 2(b). So $`\nu_i(U)`$ and $`E_i(U)`$ keep their values until $`U`$ is cut or, if $`U`$ is a region of round $`i`$, until the end of round $`i`$. For $`i=0`$ and $`U=V(G_0)`$ we use the same formula with $`E_0=0`$. There are no cuts then, so $`\nu_0(V(G_0))\le\sum_{j\ge0}2\cdot4^{-j}\le3`$, where $`M(\tau_0)`$ is read as $`0`$.

A single vertex $`v`$ has $`\nu_i(v)\le10`$, because $`D_j\le n`$, $`d_v\le\sqrt n`$ and $`\lambda_{ij}\le4^{-(j-i)}`$.

**The cut.** Let $`U`$ be a set in round $`i`$ with $`\nu_i(U)>K`$, where $`K\ge10A_0`$. By Lemma 1 there are intervals $`I_v`$ for $`F=G[U]`$ and $`\nu=\nu_i`$. Let $`t=s-i`$, and let $`\gamma=\gamma_i`$ if $`i\lt s`$. (If $`i=s`$, then $`t=0`$ and $`\gamma`$ is irrelevant.) Let $`p_k=20(\frac32)^k`$. Then $`3\sum_{k\ge0}1/p_k+\frac25\lt1`$. So by Lemma 2(d) and Markov's inequality there is $`\theta`$ with the following properties for $`0\le k\le s-i`$.

* (C1) $`|S_\theta(k)|\le4Ap_k\sqrt{|U|}`$.
* (C2) The sum of $`d_v`$ over all $`v\in S_\theta(k)`$ with $`d_v\lt\tau_{i+k}`$ is at most $`4Ap_kM_U(\tau_{i+k})^{1/2}`$.
* (C3) At most $`4Ap_kN_U(\tau_{i+k})^{1/2}`$ vertices $`v\in S_\theta(k)`$ have $`d_v\ge\tau_{i+k}`$.
* (C4) If $`i\lt s`$, then $`\sum_{k\ge1}|P_\theta(k)|\le20s\gamma_i|U|`$ and $`|X_\theta|\le5(4s+2)A^2/\gamma_i`$. If $`i=s`$, then $`X_\theta=\emptyset`$ and there are no sets $`P_\theta(k)`$.

Let $`X_c`$ consist of $`X_\theta`$ and the vertices in (C3) for all $`k`$. Let $`S_c(k)=S_\theta(k)\setminus X_c`$, $`P_c(k)=P_\theta(k)\setminus X_c`$ and $`U_c^\pm=U^\pm\setminus X_c`$, and keep the depths. This is the cut $`c`$. By construction
```math
d_v\lt\tau_j\quad\text{for all }v\in\Phi_j .\tag{2}
```

**Growth of the measure.** There is a constant $`C_1`$ that does not depend on $`K`$ such that for every cut $`c`$ in round $`i`$ with $`\nu=\nu_i(U_c)`$
```math
\nu_i(U_c^-)+\nu_i(U_c^+)\le\nu+C_1\sqrt\nu,\qquad\nu_i(U_c^\pm)\le\tfrac{15}{16}\nu+C_1\sqrt\nu .\tag{3}
```
By Lemma 2(a), this holds without the terms $`C_1\sqrt\nu`$ if the fronts are not changed. The cut adds $`S_c(j-i)`$ to $`\Phi_j`$ for $`i\le j\le s`$. By (C2), $`E_i`$ grows by at most $`4Ap_0M_U(\tau_i)^{1/2}`$ for both sets together, where $`U=U_c`$, and $`M_U(\tau_i)/n\le\nu`$ because $`\lambda_{ii}=1`$. For $`j=i+k`$ with $`k\ge1`$ the terms with $`d_v`$ grow in total by at most
```math
\lambda_{ij}\cdot4Ap_k\sqrt{M_U(\tau_j)/n}\le4Ap_k\sqrt{\lambda_{ij}}\sqrt\nu\le80A\bigl(\tfrac34\bigr)^k\sqrt\nu,
```
and by (C1) the terms with $`\eta_{ij}`$ grow in total by at most $`4^{1-k}\cdot4Ap_k\sqrt{|U|/n}\le320A(\frac38)^k\sqrt\nu`$, because $`|U|/n\le D_i|U|/n\le\nu`$. Sum over $`k`$. This proves (3). We take $`K\ge(32C_1)^2`$. Then (3) gives
```math
\nu_i(U_c^\pm)\le\tfrac{31}{32}\nu_i(U_c).\tag{4}
```
So step 2 ends after finitely many cuts.

## 4. The tree-partition

Let $`X`$ be the union of $`X_0`$ and all sets $`X_c`$. A vertex of a region $`V`$ that is in $`\Phi_j\cup\Lambda_j`$ at the beginning of round $`j`$, or in a set $`S_c(0)`$ of a cut of round $`j`$, is in no set that is cut later. So it is not in $`X`$. We first describe which vertices of a region can be adjacent to earlier cuts.

**Lemma 5.** Let $`V\in\mathcal V_j`$ and let $`c`$ be a cut from round $`i\le j`$ with $`V\cap U_c\ne\emptyset`$. Then $`V\subseteq U_c`$, and all vertices of $`V`$ have depth more than $`2(j-i)`$ with respect to $`c`$.

*Proof.* The sets in the cut trees of all rounds form a laminar family. The region $`V`$ is contained in some leaf of a cut tree of round $`i`$. This leaf meets $`U_c`$, and $`U_c`$ is an inner node of the same tree. So the leaf is contained in $`U_c^-`$ or $`U_c^+`$. So all vertices of $`V`$ have depth at least $`1`$. In every round $`j'`$ with $`i\lt j'\le j`$ the vertices in $`S_c(j'-i)`$ and $`P_c(j'-i)`$, which are those of depth $`2(j'-i)`$ and $`2(j'-i)-1`$, were removed in step 1. ∎

**Bags.** For $`1\le j\le s`$ and $`V\in\mathcal V_{j-1}`$ let $`\Phi_j(V)=V\cap\Phi_j`$ at the end of round $`j`$. So $`\Phi_j(V)`$ consists of the part of $`V`$ in the front at the beginning of round $`j`$ and of the sets $`S_c(0)`$ of the cuts $`c`$ made in $`V`$ in round $`j`$. Let $`\Lambda_j(V)=(V\cap\Lambda_j)\setminus\Phi_j(V)`$. By Lemma 3 there is a set $`Y(V)\subseteq\Lambda_j(V)`$ such that the components of $`G[\Lambda_j(V)\setminus Y(V)]`$ have at most $`\sqrt n`$ vertices. Let
```math
\beta(V)=\Phi_j(V)\cup Y(V)\cup\bigl(V\cap N(\beta(V^*))\bigr),
```
where $`V^*\in\mathcal V_{j-2}`$ is the region that contains $`V`$ if $`j\ge2`$, and the last set is empty if $`j=1`$. Here $`N(\cdot)`$ is the set of neighbours in $`G-X`$.

For $`W\in\mathcal V_s`$ let $`W^*\in\mathcal V_{s-1}`$ be the region that contains it, let $`Y(W)\subseteq W`$ be a set from Lemma 3 such that the components of $`G[W\setminus Y(W)]`$ have at most $`\sqrt n`$ vertices, and let $`\beta(W)=Y(W)\cup(W\cap N(\beta(W^*)))`$.

**Lemma 6.** Let $`1\le j\le s`$, let $`V\in\mathcal V_{j-1}`$, and let $`W\in\mathcal V_j`$ with $`W\subseteq V`$.

* (a) $`\beta(V)\subseteq\Phi_j\cup\Lambda_j`$, so $`\beta(V)`$ is disjoint from the regions of round $`j`$.
* (b) No vertex of $`W`$ is adjacent to a vertex of $`\Lambda_j(V)`$. If $`uv`$ is an edge with $`u\in W`$ and $`v\in\Phi_j(V)`$, and if $`j\lt s`$, then $`u\in\Phi_{j+1}\cup\Lambda_{j+1}`$.
* (c) Every neighbour of $`W`$ in $`G-X`$ outside $`W`$ is in $`\Phi_j(V)`$.

*Proof.* We use induction on $`j`$. (a) This is clear for $`j=1`$. For $`j\ge2`$ we have to show that $`V\cap N(\beta(V^*))\subseteq\Phi_j\cup\Lambda_j`$. This follows from (a) and (b) for $`j-1`$, applied to $`V^*`$ and $`V`$.

(b) Let $`u\in W`$ and let $`v\in V`$ be adjacent to $`u`$. Let $`v\in\Lambda_j`$. Then $`v\in P_c(j-i)`$ for a cut $`c`$ from a round $`i\lt j`$. Since $`v\in V\cap U_c`$, Lemma 5 gives $`W\subseteq V\subseteq U_c`$, and $`u`$ has depth more than $`2(j-i)`$ with respect to $`c`$. This contradicts Lemma 2(c).

Let $`v\in\Phi_j(V)`$ and $`j\lt s`$. Then $`v\in S_c(j-i)`$ for a cut $`c`$ from a round $`i\le j`$. We claim that $`W\subseteq U_c`$. If $`i\lt j`$, this follows from Lemma 5 as before. Let $`i=j`$. Then $`U_c`$ and $`W`$ are nodes of the cut tree of $`V`$. If $`W\not\subseteq U_c`$, then they are disjoint, because $`W`$ is a leaf. So there is a cut $`c'`$ in this tree such that $`U_c`$ and $`W`$ are contained in different sets $`U_{c'}^\pm`$. By Lemma 2(b), $`u`$ and $`v`$ are not adjacent, a contradiction. So $`W\subseteq U_c`$ in both cases. By Lemma 5, $`u`$ has depth more than $`2(j-i)`$ with respect to $`c`$, and by Lemma 2(c) it has depth at most $`2(j-i)+2`$. So $`u\in P_c(j+1-i)\cup S_c(j+1-i)\subseteq\Lambda_{j+1}\cup\Phi_{j+1}`$.

(c) Let $`v\notin X\cup W`$ be adjacent to $`u\in W`$. Suppose first that $`v\notin V`$. Then $`j\ge2`$, and (c) for $`j-1`$ gives $`v\in\Phi_{j-1}(V^*)`$. By (b) for $`j-1`$ we have $`u\in\Phi_j\cup\Lambda_j`$. These sets were removed from $`V`$ in step 1 (the cuts of round $`j-1`$ or earlier are all made before round $`j`$), a contradiction to $`u\in W`$. So $`v\in V`$. By the construction, every vertex of $`V`$ outside $`X`$ is in $`\Phi_j(V)`$, in $`\Lambda_j(V)`$ or in a region of round $`j`$ inside $`V`$. By (b), $`v\notin\Lambda_j(V)`$. If $`v`$ is in another region of round $`j`$ inside $`V`$, then some cut separates the two regions, which contradicts Lemma 2(b). So $`v\in\Phi_j(V)`$. ∎

**The tree.** The nodes are the regions of the rounds $`0,\dots,s`$ with bags $`\beta(V)`$ and one node for each component $`Q`$ of a graph $`G[\Lambda_j(V)\setminus\beta(V)]`$ with $`V\in\mathcal V_{j-1}`$, $`1\le j\le s`$, or $`G[W\setminus\beta(W)]`$ with $`W\in\mathcal V_s`$. The bag of the latter node is $`V(Q)`$. The parent of a region $`V\in\mathcal V_j`$ with $`j\ge1`$ is the region of round $`j-1`$ that contains it, and the parent of $`Q`$ is the region $`V`$ or $`W`$ from which it comes. The root is the region $`V(G_0)`$ of round $`0`$. Bags may be empty.

**Lemma 7.** This is a tree-partition of $`G-X`$, and the bags of the nodes $`Q`$ have at most $`\sqrt n`$ vertices.

*Proof.* The last statement holds because $`Y(V)\subseteq\beta(V)`$. Let $`V\in\mathcal V_{j-1}`$ with $`j\le s`$. Up to vertices of $`X`$, the set $`V`$ is the disjoint union of $`\beta(V)`$, the bags of the components $`Q`$ that come from $`V`$, and the regions of round $`j`$ inside $`V`$, by Lemma 6(a). So the bags partition $`V(G)\setminus X`$.

Let $`uv`$ be an edge of $`G-X`$. Let $`V`$ be the region of the latest round that contains both ends. (The region $`V(G_0)`$ of round $`0`$ contains them, and the regions of one round are disjoint.) If $`V\in\mathcal V_s`$, then $`u`$ and $`v`$ are in $`\beta(V)`$ or in components that come from $`V`$. Since different components are not adjacent, the edge is allowed. Let $`V\in\mathcal V_{j-1}`$ with $`j\le s`$. If neither end is in a region of round $`j`$, then the ends are in $`\beta(V)`$ or in components from $`V`$, and the edge is allowed as before. Let $`u\in W\in\mathcal V_j`$. By the choice of $`V`$, $`v\notin W`$. By Lemma 6(c), $`v\in\Phi_j(V)\subseteq\beta(V)`$. So $`u\in W\cap N(\beta(V))\subseteq\beta(W)`$, and $`W`$ is a child of $`V`$. ∎

## 5. Counting

**Lemma 8.** If $`K`$ is large enough, then the following holds for every region $`V\in\mathcal V_{i-1}`$ with $`1\le i\le s`$. Let $`\nu=\nu_i(V')`$, where $`V'`$ is the root of the cut tree of $`V`$.

* (a) The number of cuts in the tree is at most $`\nu`$.
* (b) For every measure $`\mu`$ on $`V'`$, the sum of $`\sqrt{\mu(U_c)}`$ over all cuts $`c`$ in the tree is at most $`200\sqrt{\nu\,\mu(V')}`$.
* (c) The sum of $`|U_c|`$ over all cuts $`c`$ in the tree is at most $`C(1+\log(1+\nu))|V'|`$.

*Proof.* Let $`\kappa=13C_1`$ and $`g(x)=2x-\kappa\sqrt x`$. Let $`K\ge\max\{88,32\kappa^2\}`$. For $`x\ge K/32`$ we have $`\kappa\sqrt x\le x`$, so $`g(x)\ge x`$, and $`g`$ is increasing there.

Claim. If $`T`$ is the subtree of the cut tree below some node with set $`U`$, if $`x\ge\max\{\nu_i(U),K/32\}`$ and if $`\mathcal A`$ is a set of pairwise disjoint inner nodes of $`T`$, then $`\sum_{U_c\in\mathcal A}\nu_i(U_c)\le g(x)`$.

We use induction on the size of $`T`$. We may assume that $`x=\max\{\nu_i(U),K/32\}`$. If $`\mathcal A`$ is empty, the claim holds because $`g(x)\ge0`$. If $`\mathcal A=\{U\}`$, it holds because $`g(x)\ge x`$. Otherwise $`U`$ is an inner node, so $`x=\nu_i(U)>K`$, and $`\mathcal A`$ is divided among the subtrees at $`U^-`$ and $`U^+`$. By (3) and (4), there are $`x_1\ge\nu_i(U^-)`$ and $`x_2\ge\nu_i(U^+)`$ in $`[\frac1{32}x,\frac{31}{32}x]`$ with $`x\le x_1+x_2\le x+C_1\sqrt x`$. Indeed, if the sum of the two measures is less than $`x`$, we increase them until the sum is $`x`$ and neither is larger than $`\frac{31}{32}x`$. In all cases a number that is at most $`\frac{31}{32}x`$ leaves at least $`\frac1{32}x`$ for the other one. Then $`x_1,x_2\ge K/32`$ and $`\sqrt{x_1}+\sqrt{x_2}\ge(\sqrt{1/32}+\sqrt{31/32})\sqrt x\ge1.16\sqrt x`$. By induction the sum is at most
```math
g(x_1)+g(x_2)\le2x+2C_1\sqrt x-1.16\kappa\sqrt x\le g(x).
```
This proves the claim. So every set of pairwise disjoint inner nodes of the cut tree has total measure at most $`2\nu`$.

For $`a\ge0`$ let $`\mathcal C_a`$ be the set of cuts with $`2^aK\lt\nu_i(U_c)\le2^{a+1}K`$. By (4) and $`(\frac{31}{32})^{22}\lt\frac12`$, a chain of nested sets in $`\mathcal C_a`$ has at most $`22`$ members. So $`\mathcal C_a`$ is the union of at most $`22`$ families of pairwise disjoint sets. Each of them has at most $`2\nu/(2^aK)`$ members by the claim. So the number of cuts is at most $`\sum_a44\nu/(2^aK)\le88\nu/K\le\nu`$, which is (a). For each of the families the Cauchy–Schwarz inequality bounds the sum of $`\sqrt{\mu(U_c)}`$ by $`(2\nu\,\mu(V')/(2^aK))^{1/2}`$. Sum over the families and over $`a`$ to get (b), using $`22\sqrt2\sum_a2^{-a/2}\lt107`$. For (c), the families for one $`a`$ contribute at most $`22|V'|`$, and $`\mathcal C_a`$ is empty if $`2^aK\ge2\nu`$. ∎

**From one round to the next.** For $`V\in\mathcal V_{i-1}`$, $`1\le i\le s`$,
```math
\nu_i(V')\le4\frac{D_i}{D_{i-1}}\nu_{i-1}(V)\le4KLD_{i-1} .\tag{5}
```
To see this, compare the formulas. The factors $`\lambda_{ij}/\lambda_{i-1,j}`$ for $`j\ge i`$ are $`4D_i/D_{i-1}`$ and the factors $`\eta_{ij}/\eta_{i-1,j}`$ are $`4`$. The number of edges between $`V'`$ and $`V\cap\Phi_i`$ is at most the sum of $`d_v`$ over $`v\in V\cap\Phi_i`$. So $`E_i(V')/\sqrt n`$ is at most the term with $`d_v`$ for $`j=i`$ in $`\nu_{i-1}(V)`$ divided by $`\lambda_{i-1,i}`$. This also holds for $`i=1`$, where there are no fronts. For the second inequality note that $`\nu_{i-1}(V)\le K`$ and $`D_i=LD_{i-1}^2`$.

**The number of cuts.** Let $`q_i`$ be the sum of $`\nu_i(V')`$ over all $`V\in\mathcal V_{i-1}`$. By Lemma 8(a), at most $`q_i`$ cuts are made in round $`i`$. For every measure $`\mu`$ on $`V(G_0)`$, Lemma 8(b) and the Cauchy–Schwarz inequality give
```math
\sum_{c\text{ in round }i}\sqrt{\mu(U_c)}\le200\sum_{V\in\mathcal V_{i-1}}\sqrt{\nu_i(V')\,\mu(V')}\le200\sqrt{q_i\,\mu(V(G_0))} .\tag{6}
```

**Lemma 9.** There is a constant $`B`$ with $`q_i\le BD_i`$ for $`1\le i\le s`$.

*Proof.* We use induction on $`i`$. At the beginning of round $`i`$ the front $`\Phi_j`$ with $`j\ge i`$ consists of the sets $`S_c(j-i')`$ of cuts $`c`$ from rounds $`i'\lt i`$. By (C2), (2), (6) and $`M_{V(G_0)}(\tau_j)\le nD_j`$, the cuts from round $`i'`$ contribute at most
```math
\sum_c4Ap_{j-i'}\sqrt{M_{U_c}(\tau_j)}\le Cp_{j-i'}\sqrt{q_{i'}nD_j}
```
to the sum of $`d_v`$ over $`\Phi_j`$. By (C1) and (6) they contribute at most $`Cp_{j-i'}\sqrt{q_{i'}n}`$ to $`|\Phi_j|`$. The terms of $`\nu_i`$ with $`|U|`$ and $`M_U`$ contribute at most $`\sum_{j\ge i}2\lambda_{ij}D_j\le3D_i`$ to $`q_i`$. As in the proof of (5), $`E_i(V')`$ is at most the sum of $`d_v`$ over $`V\cap\Phi_i`$. With $`q_{i'}\le BD_{i'}`$ we get
```math
q_i\le3D_i+C\sqrt B\sum_{i'\lt i\le j}\left(\frac32\right)^{j-i'}\left(\lambda_{ij}\sqrt{D_{i'}D_j}+\eta_{ij}\sqrt{D_{i'}}\right).
```
Here $`\lambda_{ij}\sqrt{D_{i'}D_j}=4^{-(j-i)}D_i\sqrt{D_{i'}/D_j}\le4^{-(j-i)}4^{-(j-i')}D_i`$. Also $`\eta_{ij}\sqrt{D_{i'}}\le4\cdot4^{-(j-i)}4^{-(i-i')}\sqrt{D_i}=4\cdot4^{-(j-i')}\sqrt{D_i}`$. So both sums are at most $`CD_i\sum_{i'\lt i\le j}(\frac38)^{j-i'}\le CD_i`$. Hence $`q_i\le(3+C\sqrt B)D_i\le BD_i`$ if $`B`$ is large. ∎

**The deleted vertices.** We have $`|X_0|\le e_0\sqrt n`$. By (C4) and Lemma 9, the sets $`X_\theta`$ of all cuts have together at most
```math
\sum_{i=1}^{s-1}BD_i\cdot5(4s+2)A^2\frac{n^{9/20}}{D_i}\le Cs^2n^{9/20}\le\sqrt n
```
vertices for large $`n`$. By (C3), (6), Lemma 9 and Lemma 4, the number of other vertices in the sets $`X_c`$ is at most
```math
\sum_{i\le j}\ \sum_{c\text{ in round }i}4Ap_{j-i}\sqrt{N_{U_c}(\tau_j)}\le C\sum_{i\le j}\left(\frac32\right)^{j-i}\sqrt{D_iN(\tau_j)}\le C\sum_j\sqrt{D_jN(\tau_j)}\sum_{i\le j}\left(\frac38\right)^{j-i}\le C\sqrt n .
```
So $`|X|\le C\sqrt n`$.

**The bags.** Let $`V\in\mathcal V_{i-1}`$ with $`1\le i\le s`$. Then $`\nu_{i-1}(V)\le K`$. The parts of $`\beta(V)`$ are bounded as follows.

* The part of $`\Phi_i(V)`$ in the front at the beginning of round $`i`$ has at most $`K\sqrt n`$ vertices, because $`\eta_{i-1,i}=1`$. (For $`i=1`$ it is empty.)
* The cuts $`c`$ made in $`V`$ in round $`i`$ have by (C1) and Lemma 8(b) together at most $`C\sqrt{\nu_i(V')|V'|}`$ vertices in the sets $`S_c(0)`$. Since $`\lambda_{i-1,i-1}=1`$, we have $`D_{i-1}|V|/n\le\nu_{i-1}(V)\le K`$. With (5) the bound is at most $`C\sqrt{4KLD_{i-1}\cdot Kn/D_{i-1}}\le C\sqrt n`$.
* By (C4), Lemma 8(c) and (5), all sets $`P_c(k)`$ of all cuts of round $`i'\le s-1`$ have together at most $`20s\gamma_{i'}\cdot C(\log n)n`$ vertices. Since $`\gamma_{i'}\le n^{1/8-9/20}`$, the sets $`\Lambda_i`$ have at most $`Cs^2(\log n)n^{27/40}\le n^{3/4}`$ vertices for large $`n`$. So $`|Y(V)|\le Cn^{3/4}/n^{1/4}=C\sqrt n`$ by Lemma 3.
* Let $`i\ge2`$. By Lemma 6(c), every edge between $`V`$ and $`\beta(V^*)`$ has an end in $`\Phi_{i-1}(V^*)`$. The number of these edges is at most $`E_{i-1}(V)\le K\sqrt n`$. So $`|V\cap N(\beta(V^*))|\le K\sqrt n`$.

Finally let $`W\in\mathcal V_s`$. Then $`\nu_s(W)\le K`$, so $`|W|\le Kn/D_s=Kn^{3/4}`$ and $`E_s(W)\le K\sqrt n`$. As before, $`|\beta(W)|\le C|W|/n^{1/4}+K\sqrt n\le C\sqrt n`$. By Lemma 7, all other bags have at most $`\sqrt n`$ vertices. This proves Theorem 2. ∎

## Remarks

1. **Depth.** The tree has height at most $`s+1\le\log_2\log_2n+1`$. So $`H`$ can be chosen as an apex-forest whose forest consists of rooted trees of height $`O(\log\log n)`$.
2. **An apex is needed.** For planar graphs, $`H`$ cannot always be a forest, because then $`m`$ is at least of order $`n^{2/3}`$ for some planar graphs. This follows from a construction of Linial, Matoušek, Sheffet and Tardos, as explained [in the first source](https://arxiv.org/pdf/2212.08739#page=4). Apex-forests also cannot be replaced by fans, by the [lower bound for fan blowups](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/planar-fan-blowups/README.md).
3. **What the proof uses.** The proof uses only that the class is closed under taking induced subgraphs, that $`n`$-vertex graphs in it have $`O(n)`$ edges, and Lemma 1. (Lemma 3 also follows from Lemma 1.)
