# Definitions in `Prove2MeErdosRogersStarNumber`

Natural numbers include zero.

## `Space`

For each natural number $`n`$, $`\mathrm{Space}(n)`$ is the real Euclidean space $`\mathbb R^n`$ with coordinates indexed by $`0,\ldots,n-1`$. Its distance is
```math
d(x,y)=\left(\sum_{i=0}^{n-1}(x_i-y_i)^2\right)^{1/2}.
```
All topological terms below use the topology of this ambient space. For $`n=0`$ the space consists of the single empty tuple.

## `meetingTiles`

For every natural number $`n`$, every set $`T`$ of subsets of $`X=\mathrm{Space}(n)`$, and every subset $`K`$ of $`X`$, define
```math
\mathrm{meetingTiles}(T,K)
=\{D\in T:\ \text{there exists }x\in X\text{ with }x\in K\text{ and }x\in D\}.
```
A single point of contact suffices, including a point on the boundary.

## `HasTilingWithStarAtMost`

For natural numbers $`n,k`$, $`\mathrm{HasTilingWithStarAtMost}(n,k)`$ means that there exists a set $`T`$ of subsets of $`X=\mathrm{Space}(n)`$ satisfying all six conditions below.

1. For every $`x\in X`$ there exists $`C\in T`$ with $`x\in C`$.
2. For every compact subset $`K`$ of $`X`$, the set $`\mathrm{meetingTiles}(T,K)`$ is finite.
3. Every $`C\in T`$ is closed, is convex over $`\mathbb R`$, and has nonempty interior in $`X`$. Convexity means that for every $`x,y\in C`$ and every real $`t`$ with $`0\le t\le1`$, $`(1-t)x+ty\in C`$. Nonempty interior means that some open ball of positive radius in $`X`$ lies in $`C`$.
4. For every $`C,D\in T`$ with $`C\ne D`$, $`\mathop{\mathrm{int}}_X C\cap\mathop{\mathrm{int}}_X D=\varnothing`$.
5. There exists a real number $`R>0`$ such that for every $`C\in T`$ and all $`x,y\in C`$, $`d(x,y)\le R`$. The same $`R`$ works for all tiles.
6. For every $`C\in T`$, the extended natural cardinality of $`\mathrm{meetingTiles}(T,C)`$ is at most $`k`$, where an infinite set has cardinality $`\infty`$ in this convention. Thus at most $`k`$ distinct members of $`T`$ meet $`C`$, counting $`C`$ itself.
