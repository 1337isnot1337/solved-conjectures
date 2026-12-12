# Common cycles of length at most ten at square-root degree and above

**Theorem.** Let $`G`$ be a finite simple graph with $`n`$ vertices and $`m`$ edges. Put $`d=m/n`$. If $`d\ge0.99\sqrt n`$ and $`n`$ is sufficiently large, $`G`$ contains a bipartite subgraph with at least $`d^2/50`$ edges satisfying both of the following conditions.

* Every pair of distinct edges lies on a common simple cycle of length at most ten in the subgraph.
* Every pair of incident edges lies on a common simple cycle of length at most **six** in the subgraph.

This gives the order asked for in [Duke, Erdős and Rödl (1984), pp. 298–300](https://users.renyi.hu/~p_erdos/1984-09.pdf#page=4). The second condition is stronger than their proposed length eight for incident edges. The coefficient is inessential.

## 1. How to route the cycles

Consider a bipartite graph $`H`$ with parts $`A,B`$ and distinguished vertices $`x\in A`$ and $`y\in B`$. Assume that

1. $`y`$ is adjacent to every vertex of $`A`$,
2. every $`u\in A\setminus\{x\}`$ shares with $`x`$ at least one neighbor $`w(u)\ne y`$, and
3. each vertex of $`B\setminus\{y\}`$ has at least two neighbors.

**Routing lemma.** Such a graph satisfies both cycle conditions of the theorem.

Two distinct vertices of $`A`$ can be joined avoiding $`y`$ by a path of length at most four. Route each to $`x`$ through its chosen neighbor, using an empty path at $`x`$ itself. If the two chosen neighbors coincide, use just that neighbor. The only possible internal vertex of this path in $`A`$ is $`x`$.

For incident edges at $`y`$, use this path between their other endpoints. For incident edges at another vertex of $`B`$, use $`y`$ between their other endpoints. For two edges incident at $`u\in A`$, if one goes to $`y`$, close a square using a second neighbor of the other endpoint in $`B`$. Otherwise take a second neighbor for each of the two endpoints in $`B`$. If equal they close a square, and if different join them through $`y`$. This gives length at most six.

For disjoint edges $`ua,vb`$ with $`u,v\in A`$, first let $`a,b\ne y`$.

* If $`v\in N(a)`$, take $`q\in N(b)\setminus\{v\}`$. The path $`u,a,v,b`$ closes through $`q`$ if $`q=u`$, and through $`q,y`$ otherwise. The case $`u\in N(b)`$ is symmetric.
* If neither cross edge exists but there is a common neighbor $`p`$ of $`a,b`$, use $`u,a,p,b,v,y,u`$.
* Otherwise $`N(a)`$ and $`N(b)`$ are disjoint. Take a two-edge path through each of $`a,b`$ containing the prescribed edge there. If $`x`$ is adjacent to the middle vertex of one of these paths, make it an endpoint of that path. Designate one endpoint of each path, designating $`x`$ whenever present. Join the undesignated endpoints through $`y`$. Join the designated endpoints by the path of length at most four described above. This last path avoids $`a,b`$. Indeed, a middle vertex not adjacent to $`x`$ cannot occur on it, and if adjacent to $`x`$ it cannot be a neighbor of the designated endpoint from the other path. The only possible internal vertex in $`A`$ is $`x`$, which was never left undesignated. This makes a simple cycle of length at most $`2+2+2+4=10`$.

Finally suppose $`a=y`$. If $`u\in N(b)`$, use the square through $`u,v,y,b`$. Otherwise take a two-edge path through $`b`$ containing $`vb`$, with the same rule for including and designating $`x`$. Join its undesignated endpoint to $`y`$ and its designated endpoint to $`u`$ by the path of length at most four avoiding $`y`$. This path avoids $`b`$ by the same rule and $`u\notin N(b)`$. Together with $`uy`$ this gives length at most eight. This proves the lemma.

## 2. Finding the two centers

Delete vertices of current degree less than $`d/100`$ until none remain. This removes at most $`m/100`$ edges. Write $`m_0,n_0`$ for the remaining counts and $`D(z),N(z)`$ for degrees and neighborhoods in the remaining graph. Its minimum degree $`\delta`$ is at least $`d/100`$.

We count ordered simple paths $`x,y,u,b`$. For each directed middle edge $`yu`$ there are at least $`(D(y)-1)(D(u)-2)`$ choices of endpoints. The mean of $`D(y)D(u)`$ over directed edges is at least $`(2m_0/n_0)^2`$. Indeed the mean of $`\log D(y)`$ is

```math
\frac{1}{2m_0}\sum_z D(z)\log D(z)\ge\log(2m_0/n_0)
```

by convexity, and the same holds for $`u`$. Apply the arithmetic-geometric mean inequality. Thus the path count divided by $`2m_0`$ is at least

```math
(1-1/\delta)(1-2/\delta)(2m_0/n_0)^2\ge 3.8d^2
```

for all sufficiently large $`n`$, since $`\delta\to\infty`$ and $`m_0\ge0.99m`$.

Discard paths on which $`y`$ is the unique common neighbor of $`x,u`$. For each directed last edge $`ub`$ and each $`x`$ there is at most one such path, so at most $`2m_0 n`$ are lost. Averaging over the directed **first** edge now gives $`xy`$ on which at least $`3.8d^2-n`$ remaining paths start.

## 3. Keeping all witnesses inside

Fix that $`xy`$. For each possible third vertex $`u`$ choose $`w(u)`$ to be the **least** common neighbor of $`x,u`$ different from $`y`$, in one fixed ordering. For each $`b\notin\{x,y\}`$ write $`U_b`$ for the set of possible third vertices on the retained paths ending in $`b`$. Then

```math
\sum_b |U_b|\ge 3.8d^2-n.
```

Two distinct third vertices conflict if one is the chosen neighbor of the other. The conflict graph is triangle-free. A triangle would require a directed three-cycle of choices, as each vertex makes just one choice. All three members would be neighbors of $`x`$, adjacent to one another, so the two larger ones would both choose the smallest if their choices were within the triangle.

Greedily take disjoint nonconflicting pairs in each $`U_b`$. At most two vertices per set remain. The number of pairs, with their terminal vertex $`b`$ recorded, is therefore at least

```math
\frac{3.8d^2-n-2n}{2}\ge0.35d^2.
```

Place $`x`$ on the left and $`y`$ on the right. Assign all other vertices independently to the two sides with equal probabilities. For a pair $`u,v`$ at $`b`$, require that $`u,v`$ be on the left and $`b,w(u),w(v)`$ on the right. These requirements are consistent by the choice of the pair, even if some of the right vertices coincide. Thus each pair survives with probability at least $`1/32`$.

Choose an assignment retaining at least the expected number. Include $`xy`$, both edges to $`b`$ for every surviving pair, and for each participating $`u`$ include

```math
uy,\qquad uw(u),\qquad xw(u).
```

Ignore unused vertices. This is a subgraph of the original graph satisfying all three hypotheses of the routing lemma. Pairs at each $`b`$ are disjoint, and different $`b`$ give different edges. The pair edges alone number at least $`2(0.35/32)d^2\gt d^2/50`$, proving the stated estimate.

## 4. Order and density range

If $`d=o(n)`$ and $`d\ge0.99\sqrt n`$, take disjoint cliques of size $`\lceil4d\rceil`$ on as many blocks as fit and isolate unused vertices. These cliques have together at least $`m`$ edges for large $`n`$. Delete edges to reach exactly $`m`$. A subgraph satisfying the first condition can use edges from only one block, giving the matching $`O(d^2)`$ upper bound.

Consequently, for $`m=\lceil n^{2-\beta}\rceil`$ and every fixed $`0\lt\beta\le1/2`$, the ten-cycle guarantee has order $`n^{2-2\beta}`$. The same conclusion holds for the floor since $`\lfloor n^{3/2}\rfloor/n\ge0.99\sqrt n`$ for large $`n`$. The construction supplies the incident-edge conclusion as well. No assumption about cycles outside the retained subgraph enters the routing lemma.
