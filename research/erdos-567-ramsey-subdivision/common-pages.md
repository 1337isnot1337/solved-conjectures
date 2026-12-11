# A simultaneous degree and independence bound for the one-edge subdivision of the tetrahedron

Fix $`q\ge3`$. Let $`F_q`$ be $`K_{2,q}`$ with one edge added in the part of size $`q`$. Thus $`F_3=H_5=K_4^*`$ is $`K_4`$ with **one** edge subdivided **once**. Copies throughout are ordinary subgraphs. Put $`L(x)=\log(2+x)`$.

**Theorem.** Let $`H`$ have $`h\ge1`$ vertices. Put

```math
W(H)=\max_{\varnothing\ne U\subseteq V(H)} |U|\,\delta(H[U]).
```

Then

```math
R(F_q,H)\ll_q h+\left(\frac{W(H)}{L(W(H))}\right)^{5/4}.
\tag{1}
```

Since $`W(H)\le 2e(H)`$, for $`m`$ edges and no isolated vertices this gives

```math
R(H_5,H)\ll (m/L(m))^{5/4}.
\tag{2}
```

For a clique we obtain the stronger logarithmic saving

```math
R(F_q,K_t)\ll_q (t/L(t))^{5/2}.
\tag{3}
```

The exponent in (2) is still above the one sought in [Erdős 567(iii)](https://www.erdosproblems.com/567). The new step is to find a large induced graph whose **own maximum degree** controls both the independent set for a dense part of the opponent and the greedy extension to the remaining vertices. This avoids assuming approximate regularity.

## 1. The local independence estimate

Every $`s`$-vertex $`F_q`$-free graph $`A`$ of average degree $`a`$ satisfies

```math
\alpha(A)\gg_q s\,\frac{L(a)}{1+a}.
\tag{4}
```

Here are details so that the proof needs no external graph bounds. Every vertex neighbourhood in $`A`$ avoids $`K_{2,q-1}`$, since the centre would complete $`F_q`$ by serving as the last common neighbour and one endpoint of the added edge. In a $`b`$-vertex such neighbourhood, each pair has at most $`q-2`$ common neighbours within it. Thus the sum of $`\binom{\deg(y)}2`$ over the vertices there is at most $`(q-2)\binom b2`$. By convexity the neighbourhood has at most $`C_q b^{3/2}`$ edges.

Discard vertices of degree above $`D=2(1+a)`$. At least $`s/2`$ vertices remain. On these $`s'`$ vertices the graph has maximum degree at most $`D`$ and at most $`C_q s'D^{3/2}`$ triangles by the neighbourhood bound. Keep each vertex independently with probability $`p=c_q D^{-3/4}`$, choosing $`0<c_q\le1`$ with $`C_q c_q^2\le1/4`$. Delete every sampled vertex with sampled degree above $`4pD`$, then at most one vertex per sampled triangle. The expected losses are at most $`ps'/4`$ for each step by conditional Markov and the triangle count. Thus some triangle-free induced subgraph has at least $`ps'/2`$ vertices and maximum degree at most $`B=\max(2,4pD)`$.

For completeness, in a triangle-free graph of order $`u`$ and maximum degree at most $`B`$, take a uniformly random independent set $`I`$. Condition on its intersection with the complement of the closed neighbourhood of $`x`$. If $`j`$ neighbours of $`x`$ have no selected neighbour outside, the choices are $`x`$ alone or an arbitrary subset of these $`j`$ vertices. Thus, conditionally,

```math
B\,\Pr(x\in I)+\mathbb E|I\cap N(x)|
=\frac{B+j2^{j-1}}{1+2^j}\gg\log B.
```

Indeed for $`j\ge (\log_2 B)/2`$ the second term is at least $`j/4`$, and otherwise the first is at least $`\sqrt B/2`$. Average and sum over $`x`$. The left side sums to at most $`2B\,\mathbb E|I|`$, giving an independent set of size $`\gg u(\log B)/B`$. In the sampled graph $`B\asymp_q D^{1/4}`$ and $`\log B\gg_q L(D)`$, proving (4).

## 2. Count along a maximum-degree deletion order

Let $`G`$ be an $`n`$-vertex $`F_q`$-free graph with $`n\ge 2`$. Remove a vertex $`v`$ of current maximum degree at each of the first $`\lfloor n/2\rfloor`$ steps. Write $`A`$ for the current induced graph at that step, $`S=N_A(v)`$ and $`d=|S|=\Delta(A)`$. Charge a pair $`\{x,y\}`$ once for every $`w\in S`$ adjacent to both $`x,y\in S`$. The charge at the step is

```math
P_v=\sum_{w\in S}\binom{\deg_{A[S]}(w)}2.
```

A charged pair has adjacent common neighbours $`v,w`$ in the original graph. It therefore has at most $`q-1`$ common neighbours there. Each unordered edge $`vw`$ among them can give just one charge to this pair in the whole process, when its first endpoint is removed. Hence

```math
\sum_v P_v\le \binom{q-1}2\binom n2.
\tag{5}
```

Choose a step with $`P_v\ll_q n`$. The current graph has at least $`n/2`$ vertices. If $`d=0`$ it is edgeless. Otherwise set $`r=n/d\ge1`$. By convexity the average degree $`b`$ in $`A[S]`$ satisfies $`d\,b(b-1)/2\le P_v`$, so $`b\ll_q\sqrt r`$. Apply (4) first to $`A`$ and then to $`A[S]`$, using that $`L(x)/(1+x)`$ is decreasing. We obtain simultaneously

```math
\boxed{\displaystyle
\alpha(A)\gg_q
\max\left\{r L(n/r),\ \frac{n}{r^{3/2}}L(r)\right\},
\qquad \Delta(A)=n/r.}
\tag{6}
```

In particular $`\alpha(G)\gg_q n^{2/5}L(n)`$. For $`r\ge n^{2/5}`$ use the first term at $`n^{2/5}`$, since $`rL(n/r)`$ increases. For $`r\le n^{2/5}`$ use the second, since $`L(r)/r^{3/2}`$ decreases. This proves (3) by inversion.

## 3. Embed the core first

Assume $`n\ge4h`$ and that the complement of $`G`$ has no copy of $`H`$. Then $`d>0`$ in the step just found. Repeatedly remove from $`H`$ any vertex of current degree at most $`r/4`$, leaving a subgraph $`J`$, possibly empty.

If $`|V(J)|\le\alpha(A)`$, place $`J`$ on an independent set of $`A`$. Reinsert the removed vertices in reverse order. At each step at most $`r/4`$ already placed neighbours forbid at most $`(r/4)d=n/4`$ vertices by adjacency in $`A`$. Fewer than $`h\le n/4`$ places are occupied and $`|V(A)|\ge n/2`$. Thus every step succeeds, a contradiction. It follows that $`J`$ has more than $`\alpha(A)`$ vertices and minimum degree above $`r/4`$. In particular

```math
W(H)\gt \frac r4\alpha(A)
\gg_q \max\left\{r^2 L(n/r),\ \frac{n}{\sqrt r}L(r)\right\}
\gg_q n^{4/5}L(n).
\tag{7}
```

Again split at $`r=n^{2/5}`$. The first expression is increasing, and the second is decreasing because $`\log(2+r)\ge 2r/(2+r)`$ for $`r\ge1`$ (the difference is minimized at $`r=2`$). Inverting (7) gives (1). In both inversions we use that $`x^\beta L(x)`$ is increasing and takes a value comparable with $`y`$ at $`x=(y/L(y))^{1/\beta}`$ for fixed positive $`\beta`$ and large $`y`$. Bounded orders are absorbed into the constants.

The case $`q=3`$ of the diamond count is closely related to the final remarks of [Bradač, Gishboliner and Sudakov](https://arxiv.org/abs/2202.10388). For the degree split compare [Demin, Lemma on degree-split embedding](https://doi.org/10.5281/zenodo.25081176). The use of one deletion order in (5)–(7) lets the common-neighbour count control a core chosen at the actual extension threshold.
