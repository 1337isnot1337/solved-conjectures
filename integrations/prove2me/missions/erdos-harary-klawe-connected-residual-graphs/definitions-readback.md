# Residual graphs and the comparison graph

Let $m,n$ be arbitrary nonnegative integers. For every nonnegative integer $r$, write $`[r]=\{0,\ldots,r-1\}`$, with $[0]=\varnothing$, and let $K_r$ be the complete simple graph on $[r]$.

Let $G$ be a simple undirected graph on any vertex set $V$, with no finiteness assumption. Write $v\sim_G w$ for adjacency. For fixed $G$ and $n$, define a condition $R_k(S)$ for every nonnegative integer $k$ and every subset $S\subseteq V$ by recursion.

- $R_0(S)$ holds exactly when there exists a graph isomorphism from the induced graph $G[S]$ onto $K_n$. Thus $S$ has exactly $n$ vertices and every two distinct vertices of $S$ are adjacent. When $n=0$, this requires $S=\varnothing$.
- $R_{k+1}(S)$ holds exactly when $S$ is nonempty and, for every $v\in S$, the condition $`R_k(S_v)`$ holds, where

```math
S_v=\{w\in S\mid w\ne v\ \text{and}\ v\not\sim_G w\}.
```

Each step deletes the chosen vertex and all its neighbors from the current set. Adjacency is always measured in $G$, and $n$ stays fixed throughout the recursion.

The graph $G$ is **connected residual with parameters $(m,n)$** exactly when $G$ is connected and $R_m(V)$ holds. Here connectedness means that $V$ is nonempty and every pair of vertices can be joined by a finite walk in $G$. The definition imposes connectedness only on the starting graph.

The **comparison graph** is the Cartesian product $`K_{m+1}\square K_{n+m}`$. Its vertex set is $[m+1]\times[n+m]$. Two vertices $(i,j)$ and $(i',j')$ are adjacent exactly when $i=i'$ and $j\ne j'$, or $j=j'$ and $i\ne i'$.
