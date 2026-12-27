# A degree inequality and an edge with many common neighbors

Let $n$ be any nonnegative integer and let $G$ be any simple undirected graph on $`V=\{0,\ldots,n-1\}`$, empty for $n=0$. Write $m=|E(G)|$, counting each unordered edge once. For $x\in V$, let $N(x)$ be its set of neighbors in $G$ and $d(x)=|N(x)|$. Put

```math
D=\sum_{x\in V}d(x)^2,
\qquad c(u,v)=|N(u)\cap N(v)|.
```

Thus $c(u,v)$ counts the vertices adjacent to both $u$ and $v$.

If $n^2<4m$, then both of the following hold.

**1.** The sum of squared degrees satisfies $4m^2\le nD$.

**2.** There exist vertices $u,v\in V$ with $`\{u,v\}\in E(G)`$ such that

```math
3D\le m\bigl(3(d(u)+c(u,v))+n\bigr).
```

The two endpoints are distinct. One may choose which endpoint to call $u$. The second inequality is required for that choice of $u$ and $v$, with no requirement that it also hold after interchanging them.
