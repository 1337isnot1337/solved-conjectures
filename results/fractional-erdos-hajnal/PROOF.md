# Graphs whose four-cycle-free subgraphs are 10-colourable

Claude and Cinna Davis · 27 December 2026 · [Result page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fractional-erdos-hajnal/README.md)

**Conjecture** (Mohar and Wu, [*Triangle-free subgraphs with large fractional chromatic number*, Conjecture 4](https://arxiv.org/pdf/1808.01605#page=2)). For every real $`x\ge1`$ and integer $`g\ge3`$ there is $`k(x,g)`$ such that every graph $`G`$ with $`\chi_f(G)\ge k(x,g)`$ contains a subgraph $`H`$ of girth at least $`g`$ with $`\chi_f(H)\ge x`$.

**Theorem.** For every integer $`q\ge1`$ there is a finite graph $`G`$ with $`\chi_f(G)>q`$ in which every subgraph without a four-cycle is 10-colourable.

A graph of girth at least five has no four-cycle, and $`\chi_f\le\chi`$. So the conjecture is false for every $`g\ge5`$, already for each $`x>10`$. It is trivial for $`g=3`$, and Mohar and Wu proved it for $`g=4`$.

"Subgraph" means any subgraph, not only induced ones. $`\log`$ is the natural logarithm.

## The random graph

Put $`C=16q^2`$, $`m=C^2`$ and $`\Delta=C+7m`$. Let $`B`$ be an even integer that is large in terms of $`q`$. For $`1\le j\le C`$ let

```math
n_j=B^{(3^{C-1}-3^{j-1})/2},
```

so that $`n_1>\dots>n_C=1`$ and consecutive sizes differ by a factor of at least $`B`$. For $`j\ge2`$ put $`R_j=n_{j-1}/n_j=B^{3^{j-2}}`$ and $`t_j=R_j/2`$. Put $`t_1=1`$. Comparing exponents gives

```math
n_1=n_jR_j^{3/2}B^{-1/2}\quad(j\ge2),\qquad n_{i-1}^3=B\,n_1^2\,n_i\quad(i\ge2).\tag{1}
```

Take disjoint sets $`V_1,\dots,V_C`$ with $`|V_j|=n_j`$ and let $`V`$ be their union. Put $`U_j=V_j\times[t_j]`$. For $`v\in V_j`$ the set $`F_v=\{v\}\times[t_j]`$ is the *fibre* of $`v`$.

For all $`i\lt j`$ and $`v\in V_i`$ choose $`a_j(v)\in U_j`$ uniformly at random, all choices independent. The graph $`G`$ has vertex set $`U_1\cup\dots\cup U_C`$. For each $`v\in V_i`$ and $`j>i`$, every vertex of $`F_v`$ is joined to $`a_j(v)`$. There are no other edges. The vertices $`a_j(v)`$ are the *out-neighbours* of the vertices of $`F_v`$. There are at most $`C-1`$ of them, in different later parts, and all vertices of one fibre have the same ones.

Each of the next three lemmas holds with probability at least $`7/8`$ once $`B`$ is large. So some $`G`$ satisfies all three.

## Lemma 1. The fractional chromatic number is large

**Lemma 1.** With probability at least $`7/8`$, $`\chi_f(G)>q`$.

*Proof.* Give each vertex of $`U_j`$ weight $`1/|U_j|`$, for a total of $`C`$. If $`\chi_f(G)\le q`$, then some independent set $`I`$ has weight at least $`C/q=16q`$. Let $`w_j`$ be the weight of $`I\cap U_j`$ and $`J=\{j:w_j\ge1/(2q)\}`$. Then $`\sum_{j\in J}w_j\ge16q-C/(2q)=8q`$. Let $`i=\min J`$. Since $`w_i\le1\lt8q`$, the set $`J`$ has another element, so $`i\le C-1`$.

Let $`K`$ be the set of $`v\in V_i`$ whose fibre meets $`I`$. Then $`|K|\ge w_in_i`$, and $`a_j(v)\notin I`$ for all $`v\in K`$ and $`j\in J\setminus\{i\}`$. For fixed $`K`$ and fixed sets $`I\cap U_j`$ with $`j>i`$, this has probability at most

```math
\prod_{j\in J\setminus\{i\}}(1-w_j)^{|K|}\le\exp\bigl(-w_in_i(8q-w_i)\bigr)\le e^{-3n_i}.
```

The last step holds because $`w(8q-w)`$ is increasing on $`[1/(2q),1]`$ and equals $`4-1/(4q^2)`$ at the left end. Also $`\sum_{j>i}|U_j|=\frac12\sum_{j>i}n_{j-1}\le n_i`$, so there are at most $`2^{2n_i}`$ choices of $`K`$ and the sets $`I\cap U_j`$. As $`n_i\ge B`$ for $`i\le C-1`$, the total probability is at most $`C\,(4e^{-3})^{B}\le1/8`$ for large $`B`$. ∎

## Lemma 2. Few repeated choices

**Lemma 2.** With probability at least $`7/8`$ there are no nonempty sets $`S\subseteq V`$ and $`T\subseteq V(G)`$ with these three properties.

1. $`T`$ has at most $`m`$ vertices in each fibre.
2. Every $`v\in S`$ has $`a_j(v)\in T`$ for at least two values of $`j`$.
3. Every $`u\in T`$ equals $`a_j(v)`$, for some $`j`$, for at least eight $`v\in S`$.

*Proof.* Suppose $`S`$ and $`T`$ exist. Put $`\sigma_i=|S\cap V_i|`$, $`\sigma=|S|`$, $`\mu_j=|T\cap U_j|`$, $`D_v=\{j:a_j(v)\in T\}`$ and $`E_j=|\{v\in S:j\in D_v\}|`$. Then

```math
|D_v|\ge2,\qquad 8\mu_j\le E_j\le\sigma,\qquad \mu_j\le mn_j,\qquad \mu_1=0.
```

For $`\mu_j>0`$ let $`y_j=\log(n_jt_j/\mu_j)`$. Then $`t_j\le me^{y_j}`$, and $`y_j>0`$ because $`t_j\ge B/2>m`$. For $`i\lt j`$, by (1),

```math
n_i\le n_1\le n_j(2t_j)^{3/2}=2^{3/2}\,(n_jt_j)\,t_j^{1/2}\le3\sqrt m\,\mu_j\,e^{3y_j/2}.\tag{2}
```

Fix the numbers $`\sigma_i,\mu_j`$. We bound the expected number of triples $`(S,T,(D_v)_{v\in S})`$. For a fixed triple, the probability that $`a_j(v)\in T`$ for all $`v\in S`$ and $`j\in D_v`$ is $`\exp(-\sum_{v\in S}\sum_{j\in D_v}y_j)`$. The number of choices of $`S`$ is at most $`\prod_i(en_i/\sigma_i)^{\sigma_i}`$, and of $`(D_v)`$ at most $`2^{C\sigma}`$. The number of choices of $`T`$ is at most

```math
\prod_j\Bigl(\frac{en_jt_j}{\mu_j}\Bigr)^{\mu_j}=\exp\Bigl(\sum_j\mu_j(1+y_j)\Bigr)\le\exp\Bigl(\frac18\sum_{v\in S}\sum_{j\in D_v}(1+y_j)\Bigr).
```

So the expected number is at most

```math
2^{C\sigma}e^{C\sigma/8}\prod_i\ \prod_{v\in S\cap V_i}\frac{en_i}{\sigma_i}\exp\Bigl(-\frac78\sum_{j\in D_v}y_j\Bigr).
```

For $`v\in S\cap V_i`$ let $`j\in D_v`$ minimise $`y_j`$. Then $`j>i`$, and since $`|D_v|\ge2`$ the last exponential is at most $`e^{-7y_j/4}`$. By (2) the factor of $`v`$ is at most

```math
3e\sqrt m\,\frac{\mu_j}{\sigma_i}\,e^{-y_j/4}\le3e\sqrt m\,\frac{\sigma}{\sigma_i}\Bigl(\frac{2m}B\Bigr)^{1/4},
```

where we used $`e^{-y_j}\le m/t_j\le2m/B`$. Also $`\prod_i(\sigma/\sigma_i)^{\sigma_i}\le C^\sigma`$. So the expected number is at most $`\bigl(A(2m/B)^{1/4}\bigr)^\sigma`$, where $`A`$ depends only on $`C`$. For given $`\sigma`$ there are at most $`(\sigma+1)^{2C}\le4^{C\sigma}`$ possible vectors $`(\sigma_i),(\mu_j)`$. Summing over $`\sigma\ge1`$, the total is at most $`\sum_{\sigma\ge1}\bigl(4^CA(2m/B)^{1/4}\bigr)^\sigma\le1/8`$ for large $`B`$. ∎

## Lemma 3. Bounded-degree subgraphs of the projection

Let $`G_0`$ be the graph on $`V`$ in which $`v\in V_i`$ is joined, for each $`j>i`$, to the vertex of $`V_j`$ whose fibre contains $`a_j(v)`$. These neighbours are independent and uniform in $`V_j`$. The next lemma is [Lemma 4.5 of Nguyen and Walczak](https://arxiv.org/pdf/2609.40192v2#page=9), who state it with probability greater than $`1/2`$. It goes back to Janzer, Steiner and Sudakov and to Kohlmeyer and Kruer. The same argument gives $`7/8`$ for large $`B`$, and it is included here in full.

**Lemma 3.** With probability at least $`7/8`$, every nonempty subgraph of $`G_0`$ with maximum degree at most $`\Delta`$ has average degree less than six.

*Proof.* Let $`L_i=V_1\cup\dots\cup V_{i-1}`$. We first show that with probability at least $`7/8`$, for every $`i\ge2`$, each $`W\subseteq L_i`$ with $`|W|\le4\Delta n_i`$ spans at most $`3|W|/2`$ edges of $`G_0`$.

This is clear for $`|W|\le4`$. Let $`|W|=r\ge5`$ and $`p=\lceil3r/2\rceil`$. There are at most $`(2en_1/r)^r`$ sets $`W`$, and at most $`(er^2/(2p))^p\le r^p`$ sets of $`p`$ pairs in $`W`$. All pairs of a given set are edges with probability at most $`n_{i-1}^{-p}`$: choices for different parts or different vertices are independent, and a vertex has only one neighbour in each later part. Since $`r\le4\Delta n_i\le n_{i-1}`$, the expected number of bad sets of size $`r`$ is at most

```math
\Bigl(\frac{2en_1}r\Bigr)^r\Bigl(\frac r{n_{i-1}}\Bigr)^{3r/2}=\Bigl(\frac{4e^2n_1^2r}{n_{i-1}^3}\Bigr)^{r/2}\le\Bigl(\frac{16e^2\Delta n_1^2n_i}{n_{i-1}^3}\Bigr)^{r/2}=\Bigl(\frac{16e^2\Delta}B\Bigr)^{r/2}
```

by (1). The sum over $`r\ge5`$ and $`i\le C`$ is at most $`1/8`$ for large $`B`$.

Now let $`Q`$ be a nonempty subgraph with $`N`$ vertices and maximum degree at most $`\Delta`$. Let $`i\ge0`$ be minimal such that $`Q`$ has fewer than $`N/(2\Delta)`$ vertices in $`V_{i+1}\cup\dots\cup V_C`$. Then $`1\le i\le C`$, and by minimality $`N\le2\Delta(n_i+\dots+n_C)\le4\Delta n_i`$. Let $`X,Y,Z`$ be the sets of vertices of $`Q`$ in $`L_i`$, in $`V_i`$ and in the later parts. There are at most $`3|X|/2`$ edges in $`X`$, at most $`|X|`$ between $`X`$ and $`Y`$, none in $`Y`$, and fewer than $`\Delta\cdot N/(2\Delta)=N/2`$ that meet $`Z`$. In total $`Q`$ has fewer than $`5|X|/2+N/2\le3N`$ edges. ∎

## Proof of the theorem

Fix $`G`$ satisfying the three lemmas. Let $`H`$ be a subgraph without a four-cycle. Adding isolated vertices, we may assume that $`H`$ is spanning. Let $`X`$ be the set of vertices with at least two out-neighbours in $`H`$, and let $`Y`$ be the rest.

**The set $`Y`$.** Direct each edge to its later part. Then $`H[Y]`$ is acyclic with out-degree at most one. So it is a forest, and it is 2-colourable.

**Size of $`X`$ in a fibre.** Two vertices of $`F_v`$ with two common out-neighbours in $`H`$ would form a four-cycle. All vertices of $`F_v`$ choose from the same $`C-1`$ out-neighbours, so $`|X\cap F_v|\le\binom{C-1}2\le m`$.

**Splitting the pairs.** Let $`P`$ be the set of pairs $`(v,u)`$ with $`v\in V`$, $`u\in X`$ and $`u=a_j(v)`$ for some $`j`$. Repeat the following while possible.

- If some $`u\in X`$ is in at most seven remaining pairs, put these pairs in $`P_1`$ and delete $`u`$.
- If some $`v\in V`$ is in at most one remaining pair, put it in $`P_2`$ and delete $`v`$.

If vertices were left at the end, the remaining $`v`$ and $`u`$ would form nonempty sets $`S`$ and $`T`$ forbidden by Lemma 2. So $`P=P_1\cup P_2`$, each $`u\in X`$ is in at most seven pairs of $`P_1`$, and each $`v\in V`$ is in at most one pair of $`P_2`$.

**Projecting.** Replace each pair $`(v,u)`$ by the edge $`vw`$ of $`G_0`$, where $`u\in F_w`$. Let $`Q_1`$ and $`Q_2`$ be the graphs on $`V`$ obtained from $`P_1`$ and $`P_2`$. In $`Q_1`$ a vertex $`w`$ has at most $`C-1`$ later neighbours and at most $`7|X\cap F_w|\le7m`$ earlier ones. So $`Q_1`$ has maximum degree at most $`\Delta`$, and by Lemma 3 every nonempty $`W\subseteq V`$ spans fewer than $`3|W|`$ edges of $`Q_1`$. In $`Q_2`$ every vertex has at most one later neighbour, so $`W`$ spans fewer than $`|W|`$ edges of $`Q_2`$. Hence every nonempty subgraph of $`Q_1\cup Q_2`$ has average degree less than eight. This graph is 7-degenerate and has a proper colouring $`c`$ with eight colours.

**The set $`X`$.** Give the vertex $`(v,\ell)\in X`$ the colour $`c(v)`$. An edge of $`H[X]`$ joins some $`(v,\ell)`$ to $`u=a_j(v)\in X`$ with $`u\in F_w`$. Then $`(v,u)\in P`$, so $`vw`$ is an edge of $`Q_1\cup Q_2`$ and $`c(v)\ne c(w)`$. So $`H[X]`$ is 8-colourable, and $`H`$ is $`(2+8)`$-colourable. ∎

## Complete bipartite graphs in place of the four-cycle

**Theorem 2.** For all $`s,t\ge2`$ and $`q\ge1`$ there is a finite graph $`G`$ with $`\chi_f(G)>q`$ in which every $`K_{s,t}`$-free subgraph is $`(s+8)`$-colourable.

*Proof.* Run the construction with $`m=(t-1)\binom{C-1}s+1`$. Let $`H`$ be a spanning $`K_{s,t}`$-free subgraph. Let $`X`$ be the set of vertices with at least $`s`$ out-neighbours in $`H`$, and $`Y`$ the rest. Every $`s`$ out-neighbours are common to at most $`t-1`$ vertices of $`F_v`$. So $`|X\cap F_v|\le(t-1)\binom{C-1}s\le m`$. Directing edges to the later part gives $`H[Y]`$ an acyclic orientation with out-degree at most $`s-1`$, so it is $`(s-1)`$-degenerate and $`s`$-colourable. The rest of the proof is unchanged and shows that $`H[X]`$ is 8-colourable. ∎

**Corollary.** For a fixed graph $`F`$, the following are equivalent.

1. For every $`x`$ there is $`k`$ such that every graph $`G`$ with $`\chi_f(G)\ge k`$ has a subgraph $`H`$ that contains no copy of $`F`$ and has $`\chi_f(H)\ge x`$.
2. $`F`$ is not bipartite.

*Proof.* If $`F`$ is bipartite, then $`F\subseteq K_{s,s}`$ for some $`s\ge2`$. Every subgraph without a copy of $`F`$ is $`K_{s,s}`$-free, so Theorem 2 rules out (1). If $`F`$ contains an odd cycle of length $`\ell`$, then (1) follows from [Steiner’s theorem](https://arxiv.org/pdf/2608.02522#page=3) (Theorems 1.5 and 1.6 there). It gives a subgraph of large fractional chromatic number and odd girth greater than $`\ell`$. ∎

The same characterization for the ordinary chromatic number is recorded in [Nguyen and Walczak, Theorem 1.6](https://arxiv.org/pdf/2609.40192v2#page=3).
