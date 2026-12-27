# Eventual exact maxima for common graph decompositions

Let $`\mathbb N=\{0,1,2,\ldots\}`$. For $n,m\in\mathbb N$, let $\mathcal G_{n,m}$ consist of all simple undirected graphs with exactly $m$ edges on the fixed labeled vertex set $`V_n=\{0,\ldots,n-1\}`$, where $V_0=\varnothing$. Distinct edge sets give distinct graphs, even when the graphs are isomorphic.

For a set $F\subseteq\mathcal G_{n,m}$, let $d(F)$ be the least $r\in\mathbb N$ with the following property. There exist $r$ simple graphs $`H_1,\ldots,H_r`$ on $V_n$, each with at least one edge, such that for every $G\in F$ there exist simple graphs $`P_1,\ldots,P_r`$ on $V_n$ with pairwise disjoint edge sets whose union is $E(G)$ and with $P_i$ isomorphic to $H_i$ for each $1\le i\le r$. Each isomorphism is a permutation of all $n$ vertices preserving adjacency in both directions. The $H_i$ are fixed across $F$ and may repeat. The $P_i$ may depend on $G$, and the permutations may depend on both $G$ and $i$. The empty list of pieces has empty edge union, so $d(F)=0$ when $F$ is empty or consists only of edgeless graphs.

For $n\in\mathbb N$ define

```math
a(n)=\left\lfloor\frac{\max\{2n-1,0\}}{3}\right\rfloor,
\qquad
b(n)=\max\left\{0,\left\lfloor\frac{3n-1-\sqrt{n-1}}4\right\rfloor\right\}.
```

In $a(n)$ subtraction stops at zero and division rounds down. In $b(n)$ arithmetic inside the floor is real, with square root zero for negative inputs.

Both of the following assertions hold.

**1.** There exists a single $N\in\mathbb N$ such that for every $n\in\mathbb N$ with $n\ge N$, both equalities hold.

```math
   \max\{d(F):m\in\mathbb N,\ F\subseteq\mathcal G_{n,m},\ |F|=2\}=a(n),
```

```math
   \max\{d(\mathcal G_{n,m}):m\in\mathbb N,\ \mathcal G_{n,m}\ne\varnothing\}=b(n).
```

**2.** For every $k\in\mathbb N$ with $k\ge 3$ there exists $N_k\in\mathbb N$, which may depend on $k$, such that for every $n\in\mathbb N$ with $n\ge N_k$,

```math
   \max\{d(F):m\in\mathbb N,\ F\subseteq\mathcal G_{n,m},\ |F|=k\}=b(n).
```

Each maximum asserts both that every eligible family has least count at most the displayed value and that some eligible family has least count exactly that value. The edge count $m$ may be chosen separately for each maximum. In the second equality of part 1 the family must include every graph with the chosen edge count, which may be zero.
