# Two restrictions on algebraic constructions for Erdős 567(iii)

Use $`F=K_4^*`$, $`G`$, $`H`$, $`n`$, $`h`$, $`m`$ and $`\Delta`$ as in the [local theorem](local.md). These are partial results for [issue 1390](https://github.com/1337isnot1337/solved-conjectures/issues/1390). They concern whole graphs with the indicated structure. Passing to arbitrary subgraphs of an algebraic graph can destroy the hypotheses.

## Shifts

A [shift](https://doi.org/10.1016/j.disc.2008.10.005) is a graph automorphism sending every vertex to a neighbour. Suppose $`G`$ is $`F`$-free. Let $`v`$ have degree $`\Delta>0`$, and let $`S`$ be the set of images of $`v`$ under shifts. If $`|S|\ge\eta\Delta`$ with $`\eta>0`$, the complement contains every $`H`$ with

```math
 h+6m/\eta\le n.
```

Indeed, let $`vw`$ be an edge with $`x=\sigma(v)\in P=N(v)\cap N(w)`$ for a shift $`\sigma`$. We claim $`|P|\le2`$. Otherwise $`P`$ is independent and for every $`y\in P\setminus\{x\}`$ the point $`\sigma(y)`$ is adjacent to both $`x`$ and $`y`$. The first adjacency follows from $`v\sim y`$ and the second from the shift property. The only common neighbours of $`x,y`$ are $`v,w`$. There are at least two choices of $`y`$ and $`\sigma`$ is injective, so some $`y`$ maps to $`v`$. Then $`\sigma(w)`$ is adjacent to $`v=\sigma(y)`$, to $`w`$ and to $`x=\sigma(v)`$. This gives an edge inside $`P`$, a contradiction.

Every $`w\in S`$ having a neighbour $`x`$ in $`S`$ therefore has at most two neighbours in $`N(v)`$. Greedy colouring of $`G[S]`$ gives $`\alpha(G)\ge |S|/3`$. Apply the [embedding argument](local.md#embedding-the-opponent).

In particular, take a finite group and an inverse-closed subset $`D`$ avoiding its identity, with adjacency given by $`g^{-1}h\in D`$. Left multiplication by $`s\in D`$ is a shift whenever the whole conjugacy class of $`s`$ lies in $`D`$. If $`D`$ is conjugacy-invariant we can take $`\eta=1`$. This covers all undirected abelian Cayley graphs. It also gives the sharper local conclusion that every red edge lies in at most two triangles. The value two is attained in $`K_4`$.

## Matchings defined by sums

Let $`B`$ be any simple graph on $`b`$ vertices, and $`A`$ a finite abelian group of odd order $`q`$. For each edge $`ij`$ of $`B`$ choose a nonempty set $`D_{ij}=D_{ji}\subseteq A`$ with at most $`r`$ elements. Form $`G`$ on $`V(B)\times A`$ by joining $`(i,s)`$ and $`(j,t)`$ exactly when $`ij\in E(B)`$ and $`s+t\in D_{ij}`$. Each permitted sum gives a perfect matching between two fibres.

Let $`d>0`$ be the average degree of $`G`$ and $`\rho=d/(br)`$. If $`G`$ is $`F`$-free then

```math
 \alpha(G)\ge\frac{\rho^2\Delta}{4}.
 \tag{1}
```

Consequently $`n=bq\ge h+8m/\rho^2`$ suffices for a blue copy of $`H`$. In particular the dependence on $`q`$ and the number of matchings per pair disappears when $`\rho`$ is bounded below.

**Proof.** Take two distinct vertices with at least three common neighbours. The projections of all their common neighbours to $`B`$ form an independent set. To see this, suppose two of those neighbours are $`(i,s)`$ and $`(j,t)`$ with $`ij\in E(B)`$. Pick any third common neighbour. Translate the group labels on the three neighbours by $`a`$ and those on the original pair by $`-a`$. This preserves the six cross edges. Distinctness within either part is preserved by translation, and across the two parts by the different fibre indices on every cross edge. Choose $`a`$ so $`s+t+2a\in D_{ij}`$, possible since doubling is bijective. The result is an $`F`$.

Each fibre supplies at most $`r`$ neighbours of a given vertex. Thus every pair has at most $`\max(2,r\alpha(B))\le 2r\alpha(B)`$ common neighbours. Counting ordered paths of length two and using convexity gives

```math
 d(d-1)\le 2(n-1)r\alpha(B)\le 2br\alpha(G),
```

since entire fibres above an independent set of $`B`$ are independent in $`G`$. For $`d\ge2`$ this gives $`\alpha(G)\ge d^2/(4br)=\rho^2br/4`$, and $`\Delta\le br`$. For $`d\lt 2`$, the vertices preceding all their neighbours in a random ordering form an independent set of expected size at least $`n/(1+d)>n/3`$. This proves (1).

**Complete base, one matching per pair.** In this case $`G`$ must be $`K_{2,3}`$-free and $`b\le 2q+2`$. Indeed, no two common neighbours lie in the same fibre, so any three would violate the projection property. For distinct indices $`i,j`$ write $`a_{ij}`$ for the unique allowed sum. Among the $`b-2`$ values $`a_{ik}-a_{jk}`$ no value $`c`$ occurs three times, since $`(i,c)`$ and $`(j,0)`$ would have three common neighbours. This proves the bound.

The odd-order assumption matters to the projection argument. For $`B=K_5`$ over the group of order two, take every allowed sum to be one. The resulting bipartite graph avoids $`F`$, yet two distinct vertices with group label zero have three common neighbours in three pairwise adjacent fibres.

## Status

The two constructions above use different mechanisms. The first uses automorphisms of the whole red graph. The second changes labels on a single copy of a bipartite subgraph and only needs to create one more edge. Neither hypothesis is part of [the original question](https://www.erdosproblems.com/567). Written research result, self-checked, without independent review or Lean verification.
