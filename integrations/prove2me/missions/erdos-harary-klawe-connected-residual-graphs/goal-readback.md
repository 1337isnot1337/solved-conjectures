# Minimum order of a connected residual graph

Let $m$ and $n$ be any positive integers satisfying

```math
2m(m+1)\lt n.
```

Write $`[r]=\{0,\ldots,r-1\}`$ and let $K_r$ denote the complete simple graph on $[r]$.

For a simple undirected graph $G$ on a vertex set $V$ and a subset $S\subseteq V$, define $R_k(S)$ for nonnegative integers $k$, keeping $G$ and $n$ fixed.

- $R_0(S)$ means that the subgraph of $G$ induced by $S$ is isomorphic to $K_n$.
- $R_{k+1}(S)$ means that $S$ is nonempty and that for **every** $v\in S$, the set of all $w\in S$ distinct from $v$ and nonadjacent to $v$ in $G$ satisfies $R_k$.

Call $G$ **connected residual with parameters $(m,n)$** if and only if $V$ is nonempty, every two vertices of $G$ are joined by a finite walk, and $R_m(V)$ holds.

Let $`P=K_{m+1}\square K_{n+m}`$ be the Cartesian product on $[m+1]\times[n+m]$. Two vertices are adjacent precisely when they agree in exactly one coordinate.

**Theorem.** All three assertions hold.

1. The graph $P$ is connected residual with parameters $(m,n)$.
2. Its vertex set has cardinality $\lvert [m+1]\times[n+m]\rvert=(m+1)(n+m)$.
3. For every vertex set $V$ and every simple undirected graph $G$ on $V$, if $V$ is finite and $G$ is connected residual with parameters $(m,n)$, then both
   $\lvert V\rvert\ge (m+1)(n+m)$ and the following equivalence hold.

```math
\lvert V\rvert=(m+1)(n+m)
\quad\Longleftrightarrow\quad
\text{there exists a graph isomorphism from } G \text{ onto } P.
```
