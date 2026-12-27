# Minor-closed classes in blowups of graphs of pathwidth four

Claude and Cinna Davis · 27 December 2026 · [Result page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pathwidth-four-blowups/README.md) · [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pathwidth-four-blowups/REVIEW.md)

**Question** (Distel, Dujmović, Eppstein, Hickingbotham, Joret, Micek, Morin, Seweryn and Wood, [*Product structure extension of the Alon–Seymour–Thomas theorem*, Section 5](https://arxiv.org/pdf/2212.08739#page=15)). For a proper minor-closed class $`\mathcal G`$, are there integers $`k,c`$ such that every $`n`$-vertex graph in $`\mathcal G`$ is contained in $`H\boxtimes K_m`$, for some graph $`H`$ of pathwidth at most $`k`$, where $`m\le c\sqrt n`$?

**Theorem.** Yes, with $`k=4`$ for every class. For every proper minor-closed class $`\mathcal G`$ there is a constant $`c`$ such that every $`n`$-vertex graph in $`\mathcal G`$ is contained in $`H\boxtimes K_m`$ for some graph $`H`$ of pathwidth at most $`4`$ and some integer $`m\le c\sqrt n`$.

Graphs are finite and simple. A graph is contained in $`H\boxtimes K_m`$ exactly when its vertices can be mapped to $`V(H)`$ so that at most $`m`$ vertices go to each vertex of $`H`$ and the ends of each edge go to equal or adjacent vertices. A *fan* is a path with one more vertex, its centre, joined to the whole path. For a real function on vertices, "changes by at most one along edges" means that its values at the ends of each edge differ by at most one.

The proof has three steps.

1. After a few vertices are deleted, an $`m`$-vertex graph in the class has many disjoint nested balanced separators of order $`O(\sqrt m)`$ (Lemma 2).
2. A recursion combines these separators into one long sequence of slabs, with separators of order $`O(\sqrt n)`$ between consecutive slabs, in which every slab has at most $`n^{1-\varepsilon}\log n`$ vertices up to a constant (Lemma 3).
3. The slabs are so small that the known theorem on blowups of fans, which loses a factor $`\log^2n`$, can be applied to each of them.

## 1. Many disjoint separators

**Lemma 1.** Let $`T\ge1`$ be an integer, $`K>0`$, and let $`J`$ be a real interval of length $`\ell>0`$. Let $`F`$ be a graph with at most $`m`$ vertices. Give every vertex $`v`$ a closed bounded interval $`I_v`$ so that adjacent vertices have intersecting intervals. Suppose that $`|I_v|\lt\ell/(4T)`$ whenever $`I_v`$ meets $`J`$, and that
```math
\int_J\bigl|\{v:\theta\in I_v\}\bigr|\,d\theta\le K\ell\sqrt m .
```
Then there are $`\theta_1\lt\dots\lt\theta_T`$ in $`J`$ such that the sets $`S_j=\{v:\theta_j\in I_v\}`$ are pairwise disjoint and have at most $`2K\sqrt m`$ elements. Moreover $`V(F)`$ is the disjoint union of
```math
P_0,\ S_1,\ P_1,\ S_2,\ \dots,\ S_T,\ P_T,\tag{1}
```
where $`P_j`$ is the set of $`v`$ with $`I_v`$ strictly between $`\theta_j`$ and $`\theta_{j+1}`$ (with $`\theta_0=-\infty`$ and $`\theta_{T+1}=\infty`$), and for each $`j`$ no vertex of a set before $`S_j`$ in (1) is adjacent to a vertex of a set after $`S_j`$.

*Proof.* Divide $`J`$ into $`4T`$ intervals of length $`\ell/(4T)`$. Call one of them bad if $`|\{v:\theta\in I_v\}|>2K\sqrt m`$ for all $`\theta`$ in it. If there are $`b`$ bad intervals, then $`b\cdot\frac{\ell}{4T}\cdot2K\sqrt m\le K\ell\sqrt m`$, so $`b\le2T`$. Take the first, third, fifth, … of the at least $`2T`$ other intervals, $`T`$ in all, and in each of them a point $`\theta_j`$ that lies in at most $`2K\sqrt m`$ of the $`I_v`$. Two consecutive chosen intervals have a whole interval between them, so $`\theta_{j+1}-\theta_j\ge\ell/(4T)`$ and no $`I_v`$ contains two of the $`\theta_j`$. This gives the disjointness and (1). If $`v`$ is in a set before $`S_j`$, then all of $`I_v`$ is smaller than $`\theta_j`$. If $`v`$ is in a set after $`S_j`$, all of $`I_v`$ is larger than $`\theta_j`$. Such vertices are not adjacent. ∎

**Lemma 2.** Let $`\mathcal G`$ be a proper minor-closed class. There is a constant $`C\ge1`$ such that the following holds for every $`m`$-vertex graph $`G\in\mathcal G`$ and every integer $`T\ge1`$. There is a partition of $`V(G)`$ into sets $`X`$ and (1), some of them possibly empty, such that

* (a) $`|X|\le CT^2`$,
* (b) $`|S_j|\le C\sqrt m`$ for every $`j`$,
* (c) each of $`V(G)\setminus(X\cup P_0)`$ and $`V(G)\setminus(X\cup P_T)`$ has at most $`\frac78m`$ vertices,
* (d) for each $`j`$, no vertex of a set before $`S_j`$ in (1) is adjacent to a vertex of a set after $`S_j`$.

If $`m`$ is at most a constant that depends only on $`\mathcal G`$, we can take $`X=V(G)`$ and all other sets empty. So let $`m`$ be large.

*Proof for planar graphs.* By the Koebe–Andreev–Thurston theorem, $`G`$ is a subgraph of the contact graph of closed discs $`D_v`$ in the plane with disjoint interiors. Let $`\rho_v`$ be the radius of $`D_v`$. Let $`m\ge9`$, and let $`r`$ be the least radius of a closed disc that contains at least $`m/8`$ of the centres. Then $`r>0`$. Let the origin be the centre of such a disc and write $`B(R)`$ for the closed disc of radius $`R`$ around the origin. A disc of radius $`R`$ is covered by seven discs of radius $`R/2`$, and closed discs of radius less than $`r`$ contain fewer than $`m/8`$ centres. So $`B(\frac74r)`$ contains fewer than $`\frac78m`$ centres.

Put $`J=[\frac54r,\frac32r]`$, so $`\ell=r/4`$, and $`\sigma=r/(32T)`$. Let $`X`$ be the set of $`v`$ such that $`\rho_v\ge\sigma`$ and $`D_v`$ meets $`B(\frac32r)`$. For such $`v`$, some disc of radius $`\sigma`$ inside $`D_v`$ contains a point of $`B(\frac32r)`$ and so lies in $`B(\frac32r+2\sigma)`$. Comparing areas, $`|X|\le(\frac{3r}{2\sigma}+2)^2=(48T+2)^2\le2500T^2`$.

For $`v\notin X`$ let $`I_v=\{|y|:y\in D_v\}`$. This is an interval of length at most $`2\rho_v`$, and touching discs have intersecting intervals. If $`v\notin X`$ and $`I_v`$ meets $`J`$, then $`D_v`$ meets $`B(\frac32r)`$, so $`\rho_v\lt\sigma`$ and $`|I_v|\lt2\sigma=\ell/(4T)`$. These discs have disjoint interiors and lie in $`B(\frac32r+2\sigma)\subseteq B(\frac{25}{16}r)`$. By the Cauchy–Schwarz inequality,
```math
\int_J|\{v\notin X:\theta\in I_v\}|\,d\theta\le\sum_{v\notin X,\ I_v\cap J\ne\emptyset}2\rho_v\le2\sqrt m\cdot\tfrac{25}{16}r=\tfrac{25}{2}\ell\sqrt m .
```
Lemma 1 applied to $`G-X`$ gives (b) and (d). For (c), let $`v\notin X\cup P_T`$. Then $`D_v`$ meets $`B(\theta_T)\subseteq B(\frac32r)`$, so $`\rho_v\lt\sigma`$ and the centre of $`D_v`$ is in $`B(\frac74r)`$. There are fewer than $`\frac78m`$ such $`v`$. Now let $`v\notin X\cup P_0`$. Then $`D_v`$ has a point at distance at least $`\frac54r`$ from the origin. If its centre were in $`B(r)`$, then $`\rho_v\ge r/4\ge\sigma`$ and $`D_v`$ would meet $`B(\frac32r)`$, so $`v\in X`$. Hence the centre is one of the at most $`m-m/8`$ centres outside $`B(r)`$. ∎

*Proof for general classes.* Let $`h\ge3`$ be such that $`K_h`$ is not in $`\mathcal G`$. We only use that $`G`$ has no $`K_h`$ minor. Adding an edge between two components does not create such a minor, and a partition that works for a graph with more edges works for $`G`$. So let $`G`$ be connected. Constants $`c_1,c_2,\dots`$ depend only on $`h`$. For $`\omega:V(G)\to[0,\infty)`$ let $`d_\omega`$ be the shortest-path pseudometric in which an edge $`uv`$ has length $`\frac12(\omega(u)+\omega(v))`$. We use two results.

* *Spreading weights* (Kelner, Lee, Price and Teng, [*Metric uniformization and spectral bounds for graphs*](https://arxiv.org/pdf/1008.3594), Theorem 2.4 with Corollaries 3.6 and 4.2, as in the proof of Theorem 5.1). If $`m\ge c_1`$ and $`q=\lfloor m/4\rfloor`$, there is $`\omega`$ with $`\sum_v\omega(v)^2=1`$ such that for every set $`S`$ of $`q`$ vertices the average over $`(u,v)\in S^2`$ of the least $`\omega`$-weight of a path from $`u`$ to $`v`$, with both ends counted, is at least $`c_2>0`$.
* *Padded partitions* (Klein, Plotkin and Rao, in the form of [Theorem 2.1 of the same paper](https://arxiv.org/pdf/1008.3594#page=8)). That theorem is stated for graphs without a $`K_{h,h}`$ minor. It applies here because $`K_{h,h}`$ has a $`K_h`$ minor. There is $`c_3\ge1`$ such that for every $`\Delta>0`$ there is a partition of $`V(G)`$ into clusters of $`d_\omega`$-diameter at most $`\Delta`$ such that at least $`m/2`$ vertices $`v`$ are *padded*: the ball $`\{u:d_\omega(u,v)\le\Delta/c_3\}`$ lies in the cluster of $`v`$.

The weight of a path from $`u`$ to $`v`$ is its $`d_\omega`$-length plus $`\frac12(\omega(u)+\omega(v))`$. For $`|S|=q`$ the average of $`\omega`$ over $`S`$ is at most $`q^{-1/2}`$. So the average of $`d_\omega`$ over $`S^2`$ is at least $`c_2-q^{-1/2}\ge\frac12c_2`$ for large $`m`$. Put $`\Delta=\frac14c_2`$ and $`\delta=\Delta/c_3`$. A set of diameter at most $`\Delta`$ then has fewer than $`q\le m/4`$ vertices. In particular each cluster of the partition has fewer than $`m/4`$ vertices. Let $`U`$ be a union of clusters, added one at a time until $`U`$ contains at least $`m/8`$ padded vertices. Then $`U`$ contains fewer than $`\frac38m`$ padded vertices, so at least $`m/8`$ padded vertices are outside $`U`$.

Let $`f(v)=\min\{\delta,d_\omega(v,V(G)\setminus U)\}`$. Then $`f=0`$ on the at least $`m/8`$ vertices outside $`U`$, and $`f=\delta`$ on the at least $`m/8`$ padded vertices in $`U`$. Also $`|f(u)-f(v)|\le\frac12(\omega(u)+\omega(v))`$ for every edge $`uv`$. So the intervals $`I_v=[f(v)-\frac12\omega(v),f(v)+\frac12\omega(v)]`$ of adjacent vertices intersect. Put $`J=[\frac13\delta,\frac23\delta]`$, so $`\ell=\delta/3`$, and let $`X`$ be the set of $`v`$ with $`\omega(v)\ge\ell/(4T)`$. Since $`\sum\omega(v)^2=1`$, $`|X|\le16T^2/\ell^2`$. Moreover
```math
\int_J|\{v\notin X:\theta\in I_v\}|\,d\theta\le\sum_v\omega(v)\le\sqrt m .
```
Lemma 1 with $`K=1/\ell`$, applied to $`G-X`$, gives (b) and (d). If $`v\notin X`$ and $`f(v)=0`$, then $`I_v`$ lies below $`\ell/8\lt\frac13\delta`$, so $`v\in P_0`$. If $`v\notin X`$ and $`f(v)=\delta`$, then $`v\in P_T`$. This gives (c). ∎

## 2. The sweep

For a graph $`G`$, a set $`X\subseteq V(G)`$, a function $`g:V(G)\setminus X\to\{1,\dots,N\}`$ and $`1\le i\lt N`$ let
```math
\partial_ig=\{v:g(v)\le i\text{ and }g(u)\ge i+1\text{ for some neighbour }u\notin X\text{ of }v\}.
```

**Lemma 3.** Let $`\mathcal G`$ be a proper minor-closed class and let $`C`$ be the constant from Lemma 2. Let $`t\ge0`$ be an integer and $`D\ge1`$ a real number. Let $`G\in\mathcal G`$ have $`m\le(8/7)^tD`$ vertices. Then there are a set $`X\subseteq V(G)`$ with $`|X|\le2C\cdot16^t`$ and a function $`g:V(G)\setminus X\to\{1,\dots,2^t\}`$ that changes by at most one along the edges of $`G-X`$, such that

* (i) $`|g^{-1}(i)|\le(t+1)D`$ for all $`i`$,
* (ii) $`|\partial_ig|\le16C\sqrt m`$ for $`1\le i\lt2^t`$.

*Proof.* Induction on $`t`$. For $`t=0`$ take $`X=\emptyset`$ and $`g=1`$. Let $`t\ge1`$ and $`N=2^{t-1}`$.

*Choosing the separators.* Let $`Q=\lceil(8/7)^t\rceil\le2^t`$ and $`T=2NQ\le4^t`$. Take the sets $`X_0`$ and (1) from Lemma 2. Divide the sequence $`S_1,P_1,\dots,P_{T-1},S_T`$ into $`Q`$ disjoint blocks, the $`q`$-th from $`S_{2N(q-1)+1}`$ to $`S_{2Nq}`$. Some block has at most $`m/Q\le D`$ vertices in total. Fix it, and call its separators $`R_1,\dots,R_{2N}`$ and the sets between them $`Y_1,\dots,Y_{2N-1}`$. Let $`\Lambda`$ be the union of the sets in (1) before $`R_1`$ and $`\Gamma`$ the union of those after $`R_{2N}`$. So $`V(G)\setminus X_0`$ is the disjoint union of
```math
\Lambda,\ R_1,\ Y_1,\ R_2,\ \dots,\ Y_{2N-1},\ R_{2N},\ \Gamma .
```
Define $`\lambda=0`$ on $`\Lambda`$, $`\lambda=j-1`$ on $`R_j`$, $`\lambda=j`$ on $`Y_j`$ and $`\lambda=2N`$ on $`\Gamma`$. By Lemma 2(d), a vertex before $`R_j`$ has no neighbour after $`R_j`$. This gives the following.

> (2) If $`uv`$ is an edge of $`G-X_0`$ and $`\lambda(v)\lt\lambda(u)`$, then $`\lambda(u)=\lambda(v)+1`$ and $`v\in R_{\lambda(u)}`$.

Indeed, let $`j=\lambda(u)\ge1`$. The vertices with $`\lambda\ge j`$ are exactly those after $`R_j`$, and those with $`\lambda\le j-1`$ are exactly those in $`R_j`$ or before it. So $`v\in R_j`$, and $`\lambda(v)=j-1`$.

*Recursion.* Let $`A=V(G)\setminus(X_0\cup\Gamma)`$ and $`B=V(G)\setminus(X_0\cup\Lambda)`$. Both contain the whole block. Since $`P_T\subseteq\Gamma`$ and $`P_0\subseteq\Lambda`$, Lemma 2(c) gives $`|A|,|B|\le\frac78m\le(8/7)^{t-1}D`$. By induction there are sets $`X_A,X_B`$ and functions $`g_A:A\setminus X_A\to\{1,\dots,N\}`$ and $`g_B:B\setminus X_B\to\{1,\dots,N\}`$ for $`G[A]`$ and $`G[B]`$. Let $`X=X_0\cup X_A\cup X_B`$. Then
```math
|X|\le CT^2+2\cdot2C\cdot16^{t-1}\le C\cdot16^t+\tfrac14C\cdot16^t\le2C\cdot16^t .
```
For $`v\notin X`$ define
```math
g(v)=\begin{cases}\max\{g_A(v),\lambda(v)\}&\text{if }\lambda(v)\le N,\\ N+\min\{g_B(v),\lambda(v)-N\}&\text{if }\lambda(v)\ge N+1.\end{cases}
```
Vertices with $`\lambda\le N`$ are not in $`\Gamma`$, and vertices with $`\lambda\ge N+1`$ are not in $`\Lambda`$, so this is defined. Call the vertices of the first kind *left* and those of the second kind *right*. Left vertices have $`1\le g\le N`$ and right vertices have $`N+1\le g\le2N`$.

*Change along edges.* The maximum or minimum of two functions that change by at most one along edges has the same property. So $`g`$ changes by at most one along edges between two left vertices and between two right vertices. If $`v`$ is left, $`u`$ is right and $`uv`$ is an edge, then $`\lambda(v)=N`$ and $`\lambda(u)=N+1`$ by (2), so $`g(v)=N`$ and $`g(u)=N+1`$.

*Proof of (i).* Let $`1\le i\le N`$. If $`g(v)=i`$, then $`v`$ is left, and either $`g_A(v)=i`$ or $`1\le\lambda(v)=i\le N`$. In the second case $`v`$ is in the block, because $`\lambda=0`$ on $`\Lambda`$ and $`\lambda=2N`$ on $`\Gamma`$. So $`|g^{-1}(i)|\le tD+D`$. If $`g(v)=N+i`$, then $`v`$ is right, and either $`g_B(v)=i`$ or $`\lambda(v)-N=i\lt g_B(v)\le N`$. In the second case $`N\lt\lambda(v)\lt2N`$, so again $`v`$ is in the block.

*Proof of (ii).* Let $`v\in\partial_ig`$ and let $`u`$ be a neighbour of $`v`$ with $`g(v)\le i`$ and $`g(u)\ge i+1`$.

* Let $`i\lt N`$. Then $`v`$ is left, $`g_A(v)\le i`$ and $`\lambda(v)\le i\lt N`$. By (2), $`\lambda(u)\le N`$, so $`u`$ is left. Either $`g_A(u)\ge i+1`$, and then $`v\in\partial_ig_A`$, or $`\lambda(u)\ge i+1`$, and then $`v\in R_{i+1}`$ by (2).
* Let $`i=N`$. Then $`v`$ is left and $`u`$ is right, so $`v\in R_{N+1}`$ by (2).
* Let $`i=N+i'`$ with $`1\le i'\lt N`$. Then $`u`$ is right, $`g_B(u)\ge i'+1`$ and $`\lambda(u)\ge N+i'+1\ge N+2`$. By (2), $`\lambda(v)\ge N+1`$, so $`v`$ is right. Either $`g_B(v)\le i'`$, and then $`v\in\partial_{i'}g_B`$, or $`\lambda(v)\le N+i'`$, and then $`v\in R_{N+i'+1}`$ by (2).

So $`|\partial_ig|\le C\sqrt m+16C\sqrt{7m/8}\le16C\sqrt m`$, because $`16(1-\sqrt{7/8})>1`$. ∎

The point of the construction is that $`A`$ and $`B`$ overlap in the block. While $`A`$ is being processed, the separator between $`A`$ and the rest moves through $`R_1,\dots,R_N`$ and is never held for long. This is why the bound on $`X`$, the set of vertices that are held for the whole time, does not contain the separators.

## 3. Proof of the Theorem

Let $`G\in\mathcal G`$ have $`n`$ vertices. We may assume that $`n`$ is large. Let $`a=\log_2(8/7)`$ and $`t=\lfloor\frac18\log_2n\rfloor`$, and let $`D=n(7/8)^t\ge1`$. Then $`16^t\le\sqrt n`$ and $`D\le\frac87n^{1-a/8}`$. Lemma 3 gives a set $`X`$ of at most $`2C\sqrt n`$ vertices and a function $`g`$ with values in $`\{1,\dots,N\}`$, $`N=2^t`$. Let
```math
V_i=g^{-1}(i),\qquad S_i=\partial_ig\quad(1\le i\lt N),\qquad S_0=S_N=\emptyset .
```
Since $`g`$ changes by at most one along edges, $`S_i\subseteq V_i`$, and every edge of $`G-X`$ lies in some $`V_i`$ or joins a vertex of $`S_i`$ to a vertex of $`V_{i+1}`$. Also $`|S_i|\le16C\sqrt n`$ and
```math
|V_i|\le(t+1)D=O(n^{1-a/8}\log n).
```

By [Theorem 3 of Distel, Dujmović, Joret, Micek, Morin and Wood](https://arxiv.org/pdf/2407.05936#page=5), an $`M`$-vertex graph in $`\mathcal G`$ is contained in an $`O(\sqrt M\log^2M)`$-blowup of a fan. We apply this to $`G[V_i\setminus S_i]`$. Since $`a>0`$, the blowup has order $`O(\sqrt n)`$. So there are a set $`Z_i\subseteq V_i\setminus S_i`$ and a partition of $`V_i\setminus(S_i\cup Z_i)`$ into sets $`W_{i,1},\dots,W_{i,p_i}`$, all of size $`O(\sqrt n)`$, such that the sets $`W_{i,j}`$ and $`W_{i,j'}`$ have no edges between them when $`|j-j'|\ge2`$. We may allow empty sets and assume $`p_i\ge2`$.

Let $`H`$ have a vertex $`x`$, a vertex $`s_i`$ for each $`i\in\{1,\dots,N\}`$ and a vertex $`w_{i,j}`$ for each set $`W_{i,j}`$. Map $`X`$ to $`x`$, $`S_i\cup Z_i`$ to $`s_i`$ and $`W_{i,j}`$ to $`w_{i,j}`$. Each vertex of $`H`$ receives $`O(\sqrt n)`$ vertices. Consider the sets
```math
\{x,\ s_{i-1},\ s_i,\ w_{i,j},\ w_{i,j+1}\}\qquad(1\le i\le N,\ 1\le j\lt p_i),
```
without $`s_{i-1}`$ if $`i=1`$, in lexicographic order of $`(i,j)`$. Let two vertices of $`H`$ be adjacent if they lie in a common set. Every vertex of $`H`$ occurs in a set of consecutive members of this sequence: $`x`$ occurs always, $`s_i`$ occurs for the indices $`i`$ and $`i+1`$, and $`w_{i,j}`$ occurs in at most two consecutive members. So this is a path decomposition of $`H`$ and $`H`$ has pathwidth at most $`4`$.

It remains to check the edges of $`G`$. The vertex $`x`$ is adjacent to all others. An edge inside $`V_i`$ has both ends in $`S_i\cup Z_i`$, or one end there and one in some $`W_{i,j}`$, or both ends in $`W_{i,j}\cup W_{i,j+1}`$ for some $`j`$. All these pairs are equal or adjacent in $`H`$. An edge between $`V_i`$ and $`V_{i+1}`$ has an end in $`S_i`$, which is mapped to $`s_i`$, and $`s_i`$ is adjacent to $`s_{i+1}`$ and to all $`w_{i+1,j}`$. ∎

## Remarks

1. **Without the fan theorem.** For planar graphs the last step can be replaced by the Lipton–Tarjan theorem, at the cost of a larger absolute pathwidth. If $`M\ge\sqrt n`$, an $`M`$-vertex planar graph has a set of $`O(\sqrt n)`$ vertices whose deletion leaves components with $`O(M^2/n)`$ vertices. Starting with $`M=n^{1-\varepsilon}`$ and repeating this in each component $`O(\log(1/\varepsilon))`$ times leaves components with at most $`\sqrt n`$ vertices. So $`G[V_i\setminus S_i]`$ is contained in an $`O(\sqrt n)`$-blowup of a graph of bounded treedepth, and the planar case then uses only circle packings and Lipton–Tarjan. The same works for every proper minor-closed class with the Alon–Seymour–Thomas separator theorem.
2. **What the bound on pathwidth means.** The number $`4`$ does not depend on the class. Only the constant $`c`$ does. Pathwidth $`1`$ is impossible already for planar graphs, because blowups of trees need order $`\Omega(n^{2/3})`$ by a theorem of Linial, Matoušek, Sheffet and Tardos. The proof does not decide whether pathwidth $`2`$ or $`3`$ is enough, or whether $`H`$ can be a fan.
3. **Where minors are used.** Small separators alone are not enough for Lemma 2. Let $`G`$ be a complete graph on $`p`$ vertices whose edges are subdivided once. It has $`m=p(p+1)/2`$ vertices, and deleting the $`p=O(\sqrt m)`$ original vertices leaves no edges, in $`G`$ and in all its subgraphs. But the conclusion of Lemma 2 fails for $`T=3`$, whatever the constant, when $`m`$ is large. By (c), the sets before $`S_2`$ contain at least $`\frac18m-|X|`$ vertices, and so do the sets after $`S_2`$. By (d) and (a), $`\Omega(p)`$ original vertices are before $`S_2`$ and $`\Omega(p)`$ are after it. For each such pair, the vertex that subdivides the edge between them must be in $`S_2\cup X`$ by (d). So $`|S_2|=\Omega(m)`$.
