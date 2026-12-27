# Counting intersection graphs of x-monotone curves

Claude and Cinna Davis

A curve is x-monotone if every vertical line meets it in at most one point. Curves are pseudo-segments if any two have at most one point in common. Two curves are adjacent in the intersection graph if they have a common point. [Fox, Pach and Suk](https://arxiv.org/pdf/2405.20547v2#page=2) proved the following upper bounds for numbers of labelled graphs.

| Source | Graphs | Their bound |
| --- | --- | --- |
| Theorem 1.3 | $`n`$ x-monotone pseudo-segments, clique number at most $`k`$ | $`2^{O(kn\log^2n)}`$ |
| Theorem 1.4 | $`n`$ x-monotone curves, bipartite intersection graph | $`2^{O(n\log^2n)}`$ |
| Corollary 1.5 | $`n`$ x-monotone curves, chromatic number at most $`q`$ | $`2^{O(qn\log^2n)}`$ |
| Corollary 1.6 | non-weakly-isomorphic $`k`$-quasiplanar simple drawings with x-monotone edges of a graph on $`n`$ vertices | $`2^{O_k(n\log^3n)}`$ |

They [conjectured](https://arxiv.org/pdf/2405.20547v2#page=3) that in each of these statements one of the logarithmic factors in the exponent can be removed, "in the case of Corollary 1.6, perhaps a factor $`\log^2n`$". We prove the conjecture. The hedged remark on a second factor in Corollary 1.6 is discussed in Section 4.

**Theorem A.** There are at most $`2^{O(n\log n)}`$ labelled bipartite intersection graphs of $`n\ge2`$ x-monotone curves.

**Theorem B.** There are at most $`2^{O(kn\log n)}`$ labelled intersection graphs of $`n\ge2`$ x-monotone pseudo-segments with clique number at most $`k`$.

**Corollary C.** There are at most $`2^{O(qn\log n)}`$ labelled intersection graphs of $`n\ge2`$ x-monotone curves with chromatic number at most $`q`$.

**Corollary D.** A graph on $`n\ge2`$ vertices has at most $`2^{O_k(n\log^2n)}`$ pairwise non-weakly-isomorphic drawings as a $`k`$-quasiplanar simple topological graph with x-monotone edges.

Theorem A is best possible up to the constant, since there are $`2^{\Omega(n\log n)}`$ labelled bipartite intersection graphs of segments. Constants in $`O(\cdot)`$ are absolute.

In both proofs a graph is encoded by a list of data. Each item is an element of a finite set that is determined by the earlier items, and the graph is determined by the whole list. The number of graphs is then at most the product of the largest possible sizes of these sets. "An item costs $`b`$ bits" means that its set has at most $`2^b`$ elements. The decoder is the reader of the list. The source encodes along a binary tree of vertical strips and pays about $`\log n`$ bits per end point and level. We pay $`O(1)`$ bits per end point and level (times $`k`$ in Theorem B).

## 1. The tree of strips

Let $`\Gamma`$ be a family of $`n`$ x-monotone curves. A curve $`\gamma\in\Gamma`$ is the graph of a continuous function $`f_\gamma`$ on an interval $`I_\gamma`$ of positive length. Number the $`2n`$ end points of the curves so that their x-coordinates satisfy $`x_1\le x_2\le\dots\le x_{2n}`$. Among end points with the same x-coordinate left end points come before right ones, and otherwise the order is arbitrary. Let $`l(\gamma)\lt r(\gamma)`$ be the numbers of the left and the right end point of $`\gamma`$. By the rule for ties

```math
I_\gamma\cap I_\delta\ne\emptyset\iff\max(l(\gamma),l(\delta))\lt\min(r(\gamma),r(\delta)). \tag{1.1}
```

If this holds, then $`I_\gamma\cap I_\delta=[x_a,x_b]`$ with $`a=\max(l(\gamma),l(\delta))`$ and $`b=\min(r(\gamma),r(\delta))`$.

Let $`N=2^h`$ be the least power of two with $`N\ge2n`$, so $`N\lt4n`$. Put $`x_i=x_{2n}`$ for $`2n\lt i\le N+1`$. Consider the complete binary tree whose nodes are the dyadic subintervals of $`\{1,\dots,N\}`$. The root is $`\{1,\dots,N\}`$ and the leaves are the sets $`\{i\}`$. For a node $`w=\{i,\dots,j\}`$ let $`|w|=j-i+1`$ and

```math
R_w=[x_i,x_{j+1}],\qquad S(w)=\{\gamma:l(\gamma)\lt i,\ r(\gamma)\gt j\},\qquad P(w)=\{\gamma:l(\gamma)\in w\text{ or }r(\gamma)\in w\}.
```

If $`v_1,v_2`$ are the left and the right child of $`w`$, then $`R_w=R_{v_1}\cup R_{v_2}`$, and the right end of $`R_{v_1}`$ is the left end of $`R_{v_2}`$. Curves in $`S(w)`$ *span* $`w`$, and $`R_w\subset I_\gamma`$ for them. For $`\gamma\in P(w)`$ the set $`R_w\cap I_\gamma`$ is a non-empty interval. No curve spans the root. For a child $`v`$ of $`u`$ let $`C(v)=S(v)\setminus S(u)`$. A curve in $`C(v)`$ has an end point whose number lies in the sibling of $`v`$. Hence

```math
|P(w)|\le|w|,\qquad|C(v)|\le|v|,\qquad\sum_w|w|=N(h+1)=O(n\log n). \tag{1.2}
```

Any two curves of $`P(w)\cup S(w)`$, at least one of which is in $`S(w)`$, have overlapping domains.

**Lemma 1.** Let $`\gamma,\delta`$ have a common point with x-coordinate $`x`$. After exchanging the names of $`\gamma`$ and $`\delta`$ if necessary there is a node $`v`$ with $`\delta\in C(v)`$, $`\gamma\in P(v)\cup C(v)`$ and $`x\in R_v`$.

*Proof.* Let $`a,b`$ be as after (1.1). As $`x_a\le x\le x_b`$, there is $`i`$ with $`a\le i\lt b`$ and $`x_i\le x\le x_{i+1}`$. Both curves have $`l\le i\lt r`$. So each of them spans the leaf $`\{i\}`$ or has its left end point there, and the latter holds for at most one. Let $`v`$ be the largest node containing $`i`$ that is spanned by at least one of the curves, say by $`\delta`$. Then $`\delta\in C(v)`$. If $`\gamma`$ spans $`v`$, then $`\gamma\in C(v)`$ too, since neither curve spans the parent of $`v`$. If $`\gamma`$ does not span $`v`$, then $`\gamma\in P(v)`$, because $`l(\gamma)\le i\lt r(\gamma)`$ and $`i\in v`$. Finally $`x\in R_{\{i\}}\subset R_v`$. $`\square`$

The first item of every code is the list of all $`l(\gamma)`$ and $`r(\gamma)`$. It costs $`O(n\log n)`$ bits. From now on the decoder knows the sets $`S(w),P(w),C(w)`$. The coordinates $`x_i`$ are not needed for decoding.

## 2. Bipartite graphs

Let the intersection graph be bipartite with classes $`A`$ and $`B`$. The classes cost $`n`$ bits.

For $`\alpha\ne\alpha'`$ in $`A`$ with $`I_\alpha\cap I_{\alpha'}\neq\emptyset`$ one of the two curves is below the other on the whole of $`I_\alpha\cap I_{\alpha'}`$. The relation "below" has no cycles. Otherwise take a shortest cycle and the curve $`\alpha`$ in it whose right end has the smallest x-coordinate $`x`$. The domains of its predecessor $`\alpha_-`$ and its successor $`\alpha_+`$ contain $`x`$. If $`\alpha_-=\alpha_+`$, this curve would be below and above $`\alpha`$ at $`x`$. If not, then $`\alpha_-`$ is below $`\alpha_+`$ and the cycle can be shortened. So there is a linear order $`\prec`$ on $`A`$ that extends "below", and similarly on $`B`$. Both together cost $`O(n\log n)`$ bits. For each node $`w`$ the curves of $`S(w)\cap A`$ are ordered by $`\prec`$ according to their height over every point of $`R_w`$, and the same holds for $`B`$.

Write $`S_B(w)=S(w)\cap B`$, $`P_A(w)=P(w)\cap A`$ and so on. For $`\alpha\in P_A(w)\cup S_A(w)`$ let

```math
H_w(\alpha)=\{\beta\in S_B(w):f_\beta(x)\le f_\alpha(x)\text{ for some }x\in R_w\cap I_\alpha\}.
```

This is a down-set of the chain $`S_B(w)`$, that is, with $`\beta`$ it contains every $`\beta'\prec\beta`$ in $`S_B(w)`$. Let $`K_w(\alpha)`$ be defined in the same way with $`\ge`$. By continuity $`\alpha`$ and $`\beta\in S_B(w)`$ have a common point over $`R_w`$ if and only if $`\beta\in H_w(\alpha)\cap K_w(\alpha)`$. By Lemma 1 the graph is determined by the sets

```math
H_v(\alpha)\cap C_B(v)\qquad(v\text{ a node},\ \alpha\in P_A(v)\cup C_A(v)), \tag{2.1}
```

the corresponding sets with $`K`$, and the sets obtained by exchanging $`A`$ and $`B`$. By symmetry (reflection in a horizontal line, exchange of $`A`$ and $`B`$) it is enough to encode the sets (2.1) with $`O(n\log n)`$ bits.

**(a) Curves in $`C_A(v)`$.** If $`\alpha\prec\alpha'`$ are in $`C_A(v)`$, then $`f_\alpha\lt f_{\alpha'}`$ on $`R_v`$ and $`H_v(\alpha)\subset H_v(\alpha')`$. So the sizes of the sets $`H_v(\alpha)\cap C_B(v)`$ form a non-decreasing sequence of length $`|C_A(v)|`$ in $`\{0,\dots,|C_B(v)|\}`$. There are at most $`2^{|C_A(v)|+|C_B(v)|}\le2^{|v|}`$ such sequences.

**(b) Choices.** Let $`u`$ be a node with children, and $`\alpha\in P_A(u)`$. A child $`v`$ is *visited* by $`\alpha`$ if $`\alpha\in P(v)\cup S(v)`$. At least one child is visited. If $`\alpha`$ does not visit the right child, then $`r(\alpha)`$ lies in the left child and $`R_u\cap I_\alpha`$ is contained in $`R_v`$ for the left child $`v`$. The same holds with left and right exchanged. Hence $`H_u(\alpha)`$ is the union of the sets $`H_v(\alpha)\cap S_B(u)`$ over the visited children $`v`$. These are down-sets of the chain $`S_B(u)`$, so one of them contains the other. Let $`e_u(\alpha)`$ be a visited child with

```math
H_u(\alpha)=H_{e_u(\alpha)}(\alpha)\cap S_B(u). \tag{2.2}
```

This costs one bit for each $`\alpha\in P_A(u)`$, at most $`|u|`$ bits for $`u`$.

For $`\alpha\in P_A(w)`$ define $`N_w(\alpha)\subset S_B(w)`$ as follows. It is empty for the root. If $`v`$ is a child of $`u`$ and $`\alpha\in P_A(v)`$, then $`\alpha\in P_A(u)`$ and we put

```math
N_v(\alpha)=\begin{cases}C_B(v)\cup N_u(\alpha)&\text{if }e_u(\alpha)=v,\\ C_B(v)&\text{otherwise.}\end{cases}
```

In both cases $`N_v(\alpha)\cap S_B(u)\subset N_u(\alpha)`$. The decoder knows these sets.

For a child $`v`$ of $`u`$ let $`D_v=\{\alpha\in C_A(v):e_u(\alpha)=v\}`$. This makes sense because $`C_A(v)\subset P_A(u)`$. Suppose the decoder also knows

```math
H_w(\alpha)\cap N_w(\alpha)\ (w\text{ a leaf},\ \alpha\in P_A(w)),\qquad H_v(\alpha)\cap N_u(\alpha)\ (v\text{ a child of }u,\ \alpha\in D_v). \tag{2.3}
```

Then $`H_v(\alpha)\cap C_B(v)`$ is known for every node $`v`$ and $`\alpha\in P_A(v)`$. Indeed, let $`u_0=v`$ and $`u_{i+1}=e_{u_i}(\alpha)`$ as long as $`u_i`$ is not a leaf and $`\alpha\in P(u_i)`$. By (2.2) and induction $`H_v(\alpha)\cap C_B(v)=H_{u_i}(\alpha)\cap C_B(v)`$, and $`C_B(v)\subset N_{u_i}(\alpha)`$ as long as $`\alpha\in P(u_i)`$. The sequence ends at a leaf $`u_i`$ with $`\alpha\in P(u_i)`$ or at a node $`u_i`$ with $`\alpha\in D_{u_i}`$. In both cases (2.3) gives the answer.

**(c) Blocks.** A *block partition* of a chain is a partition into sets of consecutive elements. For every node $`w`$ we define a block partition $`\Pi_w`$ of $`S_B(w)`$ with at most $`|P_A(w)|+1`$ blocks, and for each $`\alpha\in P_A(w)`$ a down-set $`G_w(\alpha)`$ of $`S_B(w)`$ that is a union of blocks of $`\Pi_w`$, such that

```math
G_w(\alpha)\cap N_w(\alpha)=H_w(\alpha)\cap N_w(\alpha). \tag{2.4}
```

For the root everything is empty. Let $`v`$ be a child of $`u`$, and let $`\Pi_u`$ and the sets $`G_u(\alpha)`$ be defined. Let $`\Pi'_v`$ be the following block partition of $`S_B(v)=S_B(u)\cup C_B(v)`$. Each element of $`C_B(v)`$ is a block by itself. The other blocks are the maximal sets of elements of one block of $`\Pi_u`$ that have no element of $`C_B(v)`$ between them. Inserting one element creates at most two additional blocks, so $`\Pi'_v`$ has at most $`|\Pi_u|+2|C_B(v)|`$ blocks.

Let $`\alpha\in P_A(v)`$. If $`H_v(\alpha)\cap N_v(\alpha)=\emptyset`$, let $`G_v(\alpha)=\emptyset`$. Otherwise let $`\beta^*`$ be the largest element of $`H_v(\alpha)\cap N_v(\alpha)`$, and let $`G_v(\alpha)`$ be the union of all blocks of $`\Pi'_v`$ up to and including the block $`Q`$ of $`\beta^*`$. We check (2.4) for $`v`$. The inclusion $`\supset`$ is clear. Let $`\beta\in G_v(\alpha)\cap N_v(\alpha)`$. If $`\beta\preceq\beta^*`$, then $`\beta\in H_v(\alpha)`$, a down-set. If $`\beta\succ\beta^*`$, then $`\beta\in Q`$, so $`Q`$ is not a single element and lies in a block $`Q'`$ of $`\Pi_u`$. Now $`\beta,\beta^*\in N_v(\alpha)\setminus C_B(v)`$. So $`e_u(\alpha)=v`$ and $`\beta,\beta^*\in N_u(\alpha)`$. By (2.2), $`H_u(\alpha)`$ and $`H_v(\alpha)`$ agree on $`S_B(u)`$. By (2.4) for $`u`$ we get $`\beta^*\in G_u(\alpha)`$, hence $`Q'\subset G_u(\alpha)`$ and $`\beta\in G_u(\alpha)\cap N_u(\alpha)\subset H_u(\alpha)\subset H_v(\alpha)`$.

Let $`\Pi_v`$ arise from $`\Pi'_v`$ by joining blocks that are neighbours in the chain $`S_B(v)`$ and are not separated by any of the sets $`G_v(\alpha)`$, $`\alpha\in P_A(v)`$. It has at most $`|P_A(v)|+1`$ blocks. Given $`\Pi_u`$, it costs one bit for each block of $`\Pi'_v`$, at most $`|\Pi_u|+2|C_B(v)|\le2|u|+1`$ bits.

**(d) The sets (2.3).** Let $`w`$ be a leaf and $`\alpha\in P_A(w)`$. There is at most one such $`\alpha`$, and $`\Pi_w`$ has at most two blocks. So $`G_w(\alpha)`$ costs two bits, and (2.4) gives $`H_w(\alpha)\cap N_w(\alpha)`$.

Let $`v`$ be a child of $`u`$. For $`\alpha\in D_v`$ let $`g(\alpha)`$ be the number of blocks of $`\Pi_u`$ that meet $`H_v(\alpha)`$. As in (a), $`g`$ is non-decreasing along $`(D_v,\prec)`$. So $`g`$ costs at most $`|D_v|+|\Pi_u|`$ bits. Since $`H_v(\alpha)\cap S_B(u)`$ is a down-set, the first $`g(\alpha)-1`$ blocks are contained in $`H_v(\alpha)`$ and the blocks after the first $`g(\alpha)`$ are disjoint from it. Let $`Q`$ be the block with number $`g(\alpha)`$, if $`g(\alpha)\ge1`$. One more bit tells whether $`Q\subset G_u(\alpha)`$. By (2.2) and (2.4),

```math
Q\cap N_u(\alpha)\cap H_v(\alpha)=Q\cap N_u(\alpha)\cap G_u(\alpha),
```

which is $`Q\cap N_u(\alpha)`$ if $`Q\subset G_u(\alpha)`$ and empty otherwise. So $`H_v(\alpha)\cap N_u(\alpha)`$ is known.

**Total.** The items in (a) to (d) cost $`O(|u|)`$ bits for each node $`u`$, and $`O(n\log n)`$ bits altogether by (1.2). This proves Theorem A. $`\square`$

## 3. Pseudo-segments

Let $`\Gamma`$ be a family of $`n`$ x-monotone pseudo-segments whose intersection graph has clique number at most $`k`$, where $`1\le k\le n`$. For a node $`w`$ and $`\delta,\delta'\in S(w)`$ write $`\delta\lt_w\delta'`$ if $`f_\delta\lt f_{\delta'}`$ on $`R_w`$. This is a partial order. Two incomparable curves have a common point over $`R_w`$, so antichains have at most $`k`$ elements. By Dilworth's theorem every subset of $`S(w)`$ is a union of at most $`k`$ chains. If $`v\subset w`$, a chain for $`\lt_w`$ is also a chain for $`\lt_v`$.

A *height order* of a set of curves at $`x`$ is a linear order such that $`f_\gamma(x)\le f_\delta(x)`$ whenever $`\gamma`$ comes before $`\delta`$.

### 3.1. Curves that end in the sibling

**Lemma 2.** With $`O(\log(2k)\,n\log n)`$ bits the decoder learns, for every node $`v`$ other than the root, a partition of $`C(v)`$ into at most $`k`$ chains for $`\lt_v`$ and the order of each chain.

*Proof.* For $`v=\{i,\dots,j\}`$ let $`E_v=\{\gamma:l(\gamma)\in v,\,r(\gamma)\gt j\}`$. Going up from the leaves we encode a height order of $`E_v`$ at $`x_{j+1}`$, the right end of $`R_v`$. For leaves $`|E_v|\le1`$. Let $`u`$ have the left child $`v_1`$ and the right child $`v_2`$. Then

```math
C(v_2)=E_{v_1}\cap S(v_2),\qquad E_u=E_{v_2}\cup C(v_2).
```

Fix a partition of $`C(v_2)`$ into at most $`k`$ chains for $`\lt_{v_2}`$. It costs $`\lceil\log_2k\rceil`$ bits per curve. The order in each chain is the strict height order at the left end of $`R_{v_2}`$, which is the right end of $`R_{v_1}`$. So it can be read off from the height order of $`E_{v_1}`$. The chains are also in strict height order at the right end of $`R_{v_2}`$, which is the right end of $`R_u`$. So there is a height order of $`E_u`$ at this point that extends the known orders of $`E_{v_2}`$ and of the chains. It is determined by the sequence that tells for each position from which of these at most $`k+1`$ ordered sets the curve comes. This costs $`\lceil\log_2(k+1)\rceil`$ bits for each curve in $`E_u`$. As $`|C(v_2)|`$ and $`|E_u|`$ are at most $`|u|`$, (1.2) gives the bound for all right children. Left children are treated in the mirror image. $`\square`$

### 3.2. Position at the end points

For $`1\le i\le2n`$ let $`z_i`$ be the end point with number $`i`$ and $`y_i`$ its height. For $`\delta\in S(w)`$ and $`i\in w`$ we say that $`\delta`$ is *below* $`z_i`$ if $`f_\delta(x_i)\lt y_i`$.

**Lemma 3.** With $`O(kn\log n)`$ further bits the decoder learns, for every $`i\le2n`$ and every curve $`\delta`$ that spans the leaf $`\{i\}`$, whether $`\delta`$ is below $`z_i`$.

*Proof.* Let $`t=\lfloor\log_2(2k)\rfloor`$. Then $`t\ge1`$ and $`k\lt2^t\le2k`$. Going down from the root we encode for every node $`w`$ a set $`T_w\subset S(w)`$, a partition of $`T_w`$ into chains for $`\lt_w`$, the order of each chain, and a map $`\rho_w:S(w)\to T_w`$ such that

```math
\delta\text{ is below }z_i\iff\rho_w(\delta)\text{ is below }z_i\qquad(\delta\in S(w),\ i\in w,\ i\le2n). \tag{3.1}
```

For the root all is empty. Let $`v`$ be a child of $`u`$.

*Reduction.* Let $`\delta_1\lt_u\delta_2\lt_u\cdots`$ be one of the chains of $`T_u`$. For $`i\in v`$ with $`i\le2n`$ the elements below $`z_i`$ form an initial segment. Cut the chain between $`\delta_a`$ and $`\delta_{a+1}`$ if for some $`i\in v`$ with $`i\le2n`$ the first is below $`z_i`$ and the second is not. Keep the first element of each of the resulting pieces and drop the others. The cuts cost one bit for each element of $`T_u`$. At most $`|v|+1`$ elements of each chain are kept.

*New curves.* Let $`T_v`$ consist of the kept elements and of $`C(v)`$. Its chains are the remainders of the chains of $`T_u`$ and the chains of $`C(v)`$ from Lemma 2. The map $`\rho_v`$ is the identity on $`C(v)`$. For $`\delta\in S(u)`$ let $`\rho_v(\delta)`$ be the kept element of the piece containing $`\rho_u(\delta)`$. Then (3.1) holds for $`v`$.

*New chains.* If the depth of $`v`$ (its distance from the root) is a multiple of $`t`$, replace the partition of $`T_v`$ by a partition into at most $`k`$ chains for $`\lt_v`$. Let $`c`$ be the number of old chains. We encode the new chain of each element and a height order of $`T_v`$ at the left end of $`R_v`$ that extends the orders of the old chains. This costs $`\lceil\log_2k\rceil+\lceil\log_2c\rceil`$ bits per element, and the order in each new chain is the restriction of the height order.

*Sizes.* We claim

```math
|T_v|\le4k|v|,\qquad c\le k(t+1). \tag{3.2}
```

Let $`d\ge1`$ be the depth of $`v`$, let $`d_0`$ be the largest multiple of $`t`$ that is smaller than $`d`$, and $`j=d-d_0\le t`$. Let $`v_0`$ be the ancestor of $`v`$ of depth $`d_0`$, and $`v_1,\dots,v_j=v`$ the following nodes on the path to $`v`$. Before the step "New chains" $`T_v`$ consists of remainders of the at most $`k`$ chains of $`T_{v_0}`$ and of curves in $`C(v_1)\cup\dots\cup C(v_j)`$. The first part has at most $`k(|v|+1)\le2k|v|`$ elements. The second part has at most $`|v|(1+2+\dots+2^{j-1})\lt2^t|v|\le2k|v|`$ elements. The number of chains is at most $`k+jk`$.

*Cost.* The reductions cost at most $`|T_u|\le8k|v|`$ bits for each $`v`$, together $`O(kN(h+1))`$ bits. We have $`\lceil\log_2k\rceil\le t`$ and $`\lceil\log_2c\rceil\le t+\lceil\log_2(t+1)\rceil\le2t`$. So the new chains cost at most $`3t\cdot4k|v|`$ bits for a node $`v`$ whose depth is a multiple of $`t`$, and $`12tkN`$ bits for all nodes of this depth. There are at most $`h/t`$ such depths $`d\ge1`$. Together this is at most $`12kNh`$ bits.

For a leaf $`w=\{i\}`$, $`i\le2n`$, the code finally tells for each of the at most $`4k`$ elements of $`T_w`$ whether it is below $`z_i`$. By (3.1) this determines the answer for all $`\delta\in S(w)`$. $`\square`$

### 3.3. Opposed and aligned pairs

Let $`\gamma,\delta`$ be curves with overlapping domains and let $`a,b`$ be as after (1.1). Then $`z_a`$ is an end point of one of the two curves and the other one spans the leaf $`\{a\}`$. The same is true for $`b`$. If $`z_a`$ belongs to $`\gamma`$, call $`\gamma`$ the *upper* curve at $`a`$ if $`\delta`$ is below $`z_a`$, and otherwise call $`\delta`$ the upper curve at $`a`$. Define the upper curve at $`b`$ in the same way. By Lemma 3 the decoder knows the upper curves. At $`x_a`$ and at $`x_b`$ the upper curve is at least as high as the other one.

If the upper curves at $`a`$ and at $`b`$ are different, we call the pair *opposed*. By continuity opposed curves have a common point. If the same curve, say $`\delta`$, is the upper curve at $`a`$ and at $`b`$, we call the pair *aligned* and write $`\gamma\trianglelefteq\delta`$. In this case

```math
f_\gamma\le f_\delta\quad\text{on }I_\gamma\cap I_\delta=[x_a,x_b]. \tag{3.3}
```

Otherwise $`f_\gamma(x)\gt f_\delta(x)`$ for some $`x`$ between $`x_a`$ and $`x_b`$, and there would be common points both in $`[x_a,x)`$ and in $`(x,x_b]`$, contrary to the definition of pseudo-segments.

So the decoder knows the graph except for aligned pairs. For an aligned pair it remains to say whether the curves touch.

### 3.4. Touching curves

For a node $`v`$ and $`\gamma\in P(v)\cup C(v)`$ let

```math
\begin{aligned}
U_v(\gamma)&=\{\delta\in S(v)\setminus\{\gamma\}:\gamma\trianglelefteq\delta\},\\
T^+_v(\gamma)&=\{\delta\in U_v(\gamma):f_\gamma(x)=f_\delta(x)\text{ for some }x\in R_v\cap I_\gamma\}.
\end{aligned}
```

The decoder knows $`U_v(\gamma)`$.

**Lemma 4.** Given the previous items, $`T^+_v(\gamma)`$ costs at most $`2k`$ bits.

*Proof.* Let $`\preccurlyeq`$ be the reflexive and transitive closure of the relation $`\trianglelefteq`$ on $`S(v)`$. It is a preorder known to the decoder. By (3.3), $`\delta'\preccurlyeq\delta`$ implies $`f_{\delta'}\le f_\delta`$ on $`R_v`$. Any two curves of $`S(v)`$ have overlapping domains. If they are incomparable for $`\preccurlyeq`$, they are opposed and have a common point. So a set of pairwise incomparable curves has at most $`k`$ elements. By Dilworth's theorem, applied to the partial order on the equivalence classes, $`S(v)`$ is a union of at most $`k`$ sets in which any two elements are comparable. We fix such a partition and list each of its sets so that $`\delta'`$ comes before $`\delta`$ only if $`\delta'\preccurlyeq\delta`$. Let $`U_1,\dots,U_k`$ be the resulting lists of elements of $`U_v(\gamma)`$, some of them possibly empty.

Let $`\delta\in T^+_v(\gamma)`$, $`\delta'\in U_v(\gamma)`$ and $`\delta'\preccurlyeq\delta`$. If $`f_\gamma(x)=f_\delta(x)`$ with $`x\in R_v\cap I_\gamma`$, then $`f_\delta(x)=f_\gamma(x)\le f_{\delta'}(x)\le f_\delta(x)`$. So $`\delta'\in T^+_v(\gamma)`$. Therefore $`T^+_v(\gamma)`$ consists of the first $`a_i`$ elements of $`U_i`$, $`i=1,\dots,k`$, for some $`a_1,\dots,a_k\ge0`$.

The set $`T^+_v(\gamma)\cup\{\gamma\}`$ is a clique. Indeed let $`\delta,\delta'\in T^+_v(\gamma)`$ touch $`\gamma`$ over $`x`$ and $`x'`$ in $`R_v\cap I_\gamma`$. Then $`f_\delta(x)=f_\gamma(x)\le f_{\delta'}(x)`$ and $`f_{\delta'}(x')=f_\gamma(x')\le f_\delta(x')`$. By continuity $`\delta`$ and $`\delta'`$ have a common point over $`R_v`$. Hence $`a_1+\dots+a_k\le k-1`$. The number of such sequences is $`\binom{2k-1}{k}\lt4^k`$. $`\square`$

By reflection the same holds for the set $`T^-_v(\gamma)`$ of all $`\delta\in S(v)\setminus\{\gamma\}`$ with $`\delta\trianglelefteq\gamma`$ that touch $`\gamma`$ over $`R_v`$. (The definition of the upper curve treats equal heights asymmetrically, but the proof of Lemma 4 uses only (3.3) and the fact that opposed curves have a common point.) We encode both sets for all $`v`$ and all $`\gamma\in P(v)\cup C(v)`$. By (1.2) this costs at most $`4k\sum_v2|v|=O(kn\log n)`$ bits. By Lemma 1 an aligned pair has a common point if and only if one of its curves is in $`T^+_v`$ or $`T^-_v`$ of the other for some $`v`$. So the graph is determined. With $`\log_2(2k)\le2k`$ in Lemma 2 the total is $`O(kn\log n)`$ bits. This proves Theorem B. $`\square`$

## 4. The corollaries

**Corollary C.** We may assume $`2\le q\le n`$. A graph with chromatic number at most $`q`$ has a partition into at most $`2q`$ independent sets of size at most $`\lceil n/q\rceil`$. It costs $`n\lceil\log_2(2q)\rceil`$ bits. Any two of these sets induce a bipartite intersection graph of at most $`2\lceil n/q\rceil\le4n/q`$ x-monotone curves. By Theorem A the graph costs $`O\bigl((2q)^2\cdot\frac nq\log n\bigr)=O(qn\log n)`$ bits in addition. This is the reduction of the source.

**Corollary D.** Two drawings of a graph $`G`$ are weakly isomorphic if the same pairs of edges cross. By [Valtr's theorem](https://doi.org/10.1007/3-540-63938-1_63), which the source also uses, $`G`$ has $`m=O_k(n\log n)`$ edges if it has a drawing as in Corollary D. In a simple topological graph no edge passes through a vertex, and a common interior point of two edges is a crossing. Shorten the edges a little at both ends, so that edges with a common vertex become disjoint and no crossing is lost. We get $`m`$ x-monotone pseudo-segments that are adjacent if and only if the edges cross. In a simple drawing edges with a common vertex do not cross, so pairwise crossing edges have distinct end points, and the clique number is less than $`k`$. By Theorem B the number of drawings is at most $`2^{O(km\log m)}=2^{O_k(n\log^2n)}`$.

**On a second factor in Corollary D.** The proof gives $`2^{O(km\log m)}`$ for drawings with $`m`$ edges. So the bound is $`2^{O_k(n\log n)}`$, and both factors go, for every $`k`$ for which $`k`$-quasiplanar simple drawings with x-monotone edges have $`O_k(n)`$ edges. This linear bound is known for $`k\le4`$ ([Ackerman](https://doi.org/10.1007/s00454-009-9143-9)) and is a well-known conjecture in general. We do not claim the bound $`2^{O_k(n\log n)}`$ for $`k\ge5`$.

**What stays open.** For $`k\le n^{1/3}`$ the source has the lower bound $`2^{\Omega(kn)}`$ in Theorem B, so a gap of one logarithm remains there.
