# Bounds on the size of threshold subgraphs

For each nonnegative integer $n$, let $`V=\{0,\ldots,n-1\}`$, with $V=\varnothing$ if $n=0$. All graphs below are simple and undirected on $V$. Write $e(F)=|E(F)|$ for the number of unordered edges of a graph $F$.

A graph $H$ is a **threshold subgraph** of $G$ if and only if $E(H)\subseteq E(G)$ and there exist nonnegative integer weights $w(x)$ for all $x\in V$ and a nonnegative integer threshold $t$ such that, for every subset $S\subseteq V$,

```math
S\text{ contains both endpoints of an edge of }H
\quad\Longleftrightarrow\quad
\sum_{x\in S}w(x)>t.
```

One choice of weights and threshold must work for all subsets, including the empty set and singletons. The empty sum is zero. The subgraph may omit edges and may retain unused vertices as isolates.

Both of the following statements hold.

**1.** For every nonnegative integer $n$ and every graph $G$ on $V$ satisfying $n^2<4e(G)$, there exists a threshold subgraph $H$ of $G$ with

```math
2n<3e(H).
```

**2.** For every integer $n\ge 6$, there exists a graph $G$ on $V$ satisfying $n^2+4\le 4e(G)$ such that every threshold subgraph $H$ of this same $G$ satisfies

```math
3e(H)\le 2n+26.
```
