# An induced cycle at a fixed scale

For the [one-stability problem of De Lellis, Glaudo, Massaccesi and Vittone](https://arxiv.org/pdf/2404.17536v2#page=8), suppose $`P`$ contains the origin $`O`$. Write $`c=2\sigma`$. Each point of $`P`$ has two points of $`P`$ within distance one of it at distance at least $`c`$ from each other. Assume there is no winning packing. In particular for any collection of disjoint open balls with centres in $`P`$ and radii $`0<r_i\le1`$,

```math
c\sum r_i\le\frac12+\max_i(|x_i|+r_i).
\tag{1}
```

**Claim.** If $`c>9/7`$, the points of $`P`$ in the closed ball of radius $`346`$ about $`O`$ contain a cycle of length $`4`$ to $`839`$ in which successive distances are at most $`9/7`$ and all other distances are greater than $`9/7`$.

The threshold for the edges here is larger than the unit scale for witnesses. The witness condition is only needed at points of distance at most $`345`$ from the origin. No closedness or local finiteness of $`P`$ is required. The proof works in any proper metric space, with disjointness guaranteed by the sum of radii being no greater than the distance. In that setting (1) is the required hypothesis.

## Separating the two witnesses of the origin

Write $`t=9/7`$, $`a=t/2`$ and $`L=346`$. On $`V=P\cap\overline B(O,L)`$, join two distinct points whenever their distance is at most $`t`$. Suppose this graph is chordal, meaning that it has no induced cycle of length at least four. The two witnesses $`u,v`$ of $`O`$ are nonadjacent. Take a minimal set $`K\subset V\setminus\{u,v\}`$ whose deletion separates them. Existence follows by the minimal form of Zorn's lemma. The intersection of a chain of such separators is a separator, since a path in the complement of the intersection would be a finite path avoiding one member of the chain.

Then $`K`$ is a clique. Indeed each member must have a neighbour in both components of $`u,v`$ by minimality. If two members were nonadjacent, join them by a shortest path with interior in the component of $`u`$, and another with interior in the component of $`v`$. Together these paths would form an induced cycle of length at least four.

We will also use the following finite consequence. In a finite chordal graph, given any clique strictly smaller than the vertex set, some vertex outside the clique has a clique as its neighbourhood. To see this, use induction. If the graph is complete the assertion holds. Otherwise take a minimal separator between two nonadjacent vertices as above, possibly empty. Choose a component of its complement missing the original clique, possible because the clique outside the separator meets at most one component. Restrict to that component and the separator, with the latter as the new clique. The induction gives a vertex of the component whose neighbours are pairwise adjacent. That vertex has no other neighbours in the original graph.

Let $`A`$ consist of the points reachable from $`u`$ in $`V\setminus K`$ by steps of length at most **one**. If $`A`$ lies in the closed ball of radius $`L-1`$ about $`O`$, each point of $`A`$ has both witnesses in $`A\cup K`$. Take $`\eta>0`$ with $`1+\eta<t<c-2\eta`$. Choose finite $`\eta`$-nets within $`A`$ and $`K`$ separately. In the induced graph on the two nets, each point of the first net still has two nonadjacent neighbours, by approximating its witnesses from the appropriate nets. The second net is a clique. This contradicts the finite consequence. Thus there is a unit-step chain from $`u`$ to a point at distance greater than $`L-1`$ from $`O`$. There is also such a chain from $`v`$. Points of different chains are more than $`t`$ apart.

## Packing the two chains

For each chain start with a ball of radius $`a`$ at its first point. Process the chain in order. If the next point $`y`$ is covered by the closed balls already chosen, do nothing. Otherwise let

```math
b=\min_i \bigl(d(y,x_i)-r_i\bigr)
```

over the previous centres. We have $`0<b\le1`$, since the preceding point was covered. Add a ball at $`y`$ of radius $`\min(b,a)`$. These open balls are disjoint and they cover all the chain points when closed. The two packings together are disjoint since $`2a=t`$.

For one chain let $`S`$ be the sum of radii. The greatest distance from its initial point to a centre plus the radius there is at most

```math
(1+1/a)S-1 .
```

This holds at the start. At a new ball with radius $`r`$, the increase is at most $`b+r\le(1+1/a)r`$, using a centre attaining the minimum. The last chain point is at distance greater than $`L-2`$ from the first. Thus $`S>a(L-1)/(1+a)`$. Applying this to both chains yields

```math
c\sum r_i>\frac{2(9/7)a}{1+a}(L-1)
=\frac{162}{161}\cdot345=L+a+1/2 .
```

This contradicts (1). The graph has an induced cycle. If its length is $`n`$, take $`\lfloor n/2\rfloor`$ pairwise nonconsecutive vertices and assign radius $`a`$ to each. By (1),

```math
\lfloor n/2\rfloor\le\frac{L+a+1/2}{ca}
<\frac{L+a+1/2}{(9/7)a}=420.
```

This proves the length bound.

## What remains

This reduction applies to arbitrary sets in the one-stability model even when the witness graph has infinite components. The induced cycle may avoid the origin and its edges need not be unit steps. The claim does not establish positivity of the full one-stability minimum or settle [the density problem](https://github.com/1337isnot1337/solved-conjectures/issues/3041).
