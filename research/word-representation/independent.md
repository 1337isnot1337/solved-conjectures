# Omitting independent vertices with intersecting neighborhoods

Let $`G`$ have a semi-transitive orientation, with the [costs](tour.md) $`c`$ from that orientation. Let $`X`$ be an independent set with no isolated vertices. Set $`S=N(X)`$, $`s=|S|\ge1`$ and $`T=V\setminus(X\cup S)`$. Let $`r`$ be the cost of a cyclic ordering of $`T`$, taking zero for the empty set and one for a singleton.

**Theorem.** Suppose any two members of $`X`$ have a common neighbor. Then

```math
 R(G)\le s+1+r.
```

If there is a cyclic ordering of $`S`$ whose cost is at least $`s`$, then $`R(G)\le s+r`$. In particular this improvement holds when $`s\ge2`$ and $`S`$ is an antichain.

There is no restriction on directed paths between the vertices of $`X`$. Thus this gives a different sufficient condition from the [antichain construction](neighborhood.md). For example the half-order bound holds when $`|X|\ge s+2`$ and $`G[T]`$ has a Hamiltonian cycle, by using the cheaper direction around that cycle. One can replace $`s+2`$ by $`s`$ with the cyclic ordering hypothesis on $`S`$.

The proof also gives a test allowing disjoint neighborhoods. It uses only count vectors and an ordering of the neighbors at each full visit.

## Extending the count vectors

Write $`U=S\cup T`$. For $`i\in U`$ take

```math
 P_i(z)=
 \begin{cases}
 c(i,z)&z\in U,
 \\ \min_{a\in N(z)}(c(i,a)+c(a,z))& z\in X .
 \end{cases}
```

The second value can be three. For $`i\in S`$ take also

```math
 M_i(z)=P_i(z)+2[ z=i ]+[ iz\in E(G) ] .
```

These are legal vectors in the sense of [the count construction](tour.md#legal-moves). Indeed $`P_i(z)\ge c(i,z)`$, with equality on neighbors of $`i`$. On an edge from a member $`a`$ of $`S`$ to $`z\in X`$, in either orientation, the count of $`z`$ is at most the count of $`a`$ plus $`c(a,z)`$ by the minimum. The opposite inequality holds because it held before increasing the coordinate of $`z`$. For $`M_i`$, the starting comparison is with the usual vector $`2\mathbf1-c(\cdot,i)`$. Only nonneighbors in $`X`$ may have increased. Their new counts are the same as at $`P_i`$, and the counts on their neighbors only increased from $`P_i`$. This proves legality.

Here are sufficient shifts for moving between the vectors.

- From $`P_i`$ to $`M_i`$ no shift is needed.
- From $`P_i`$ to $`P_j`$ use $`c(i,j)`$, by the triangle inequality inside the minimum.
- From $`M_i`$ to $`P_j`$ use $`2-c(j,i)`$. On $`U`$ and neighbors of $`i`$ this is the usual triangle inequality since the target coordinates are at least the original ones. Elsewhere $`M_i(z)=P_i(z)`$ and $`c(i,j)\le2-c(j,i)`$.

## Closing the route

Choose a cyclic order of $`S`$ and make full visits $`P_i,M_i`$. The total shift is

```math
 k=\sum_{i\to j}(2-c(j,i)),
```

where the arrows denote consecutive entries, including the closing step. A linear extension costs at most $`s+1`$ in these shifts, since every internal join needs at most one. Under the additional hypothesis use the reverse of the given cyclic ordering to get $`k\le s`$. Write $`b=s+1`$ or $`b=s`$ respectively.

If $`T`$ is nonempty, insert all its first vectors in the chosen tour order into one join. Cutting $`i\to j`$ in $`S`$ and $`z\to y`$ in $`T`$ gives total shift

```math
 k+r-\big(w(z,y)+c(y,i)-c(z,j)-c(j,i)\big),
```

where $`w(z,y)`$ is the tour arc cost, one on a singleton loop. We show some pair of cuts gives shift at most $`b+r`$. Averaging the expression in parentheses over the two independent cuts gives

```math
 r/|T|-(2s-k)/s .
```

Indeed the two mixed terms have the same average. This mean is strictly greater than $`k-b-1`$, because

```math
 r/|T|+b-1-k(1-1/s)\ge r/|T|+b/s-1\gt0.
```

Use integrality. With $`T`$ empty the unmodified route suffices. The route contains a full visit, so its total shift is at least two.

## Pairs meeting the visited set

Interpolate between consecutive vectors by legal unit increments. The shift at closure produces a uniform word. Edges alternate. At each full visit to $`i`$ the two moves of $`i`$ enclose exactly one move of each neighbor and no other moves. This excludes alternation on every missing pair meeting $`S`$. Within $`T`$ use the two first vectors as in [the tour construction](tour.md#the-vectors).

For $`x\in X`$ and $`y\in T`$ choose $`i\in N(x)`$ attaining the minimum for $`P_y(x)`$. At $`P_y`$ the difference of the counts of $`x`$ and $`y`$ is $`c(y,i)+c(i,x)`$. At $`P_i`$ the difference is

```math
 c(i,x)-c(i,y)=c(y,i)+c(i,x)-2+[iy\in E(G)] .
```

Thus a nonedge is witnessed unless we need one more unit when $`iy`$ is an edge. In that case order $`y`$ before $`x`$ within the full visit to $`i`$, decreasing the difference by one before $`x`$ moves. We may ask for all the neighbors in $`T`$ before all the neighbors in $`X`$.

## Ordering the independent set

For each $`x\in X`$ form the vector $`H_x`$ of its counts at all $`P_i`$ and $`M_i`$ used above, omitting the common shifts and taking the same list of positions for every $`x`$. The **more general hypothesis** promised above is that every pair $`x,x'`$ in $`X`$ with disjoint neighborhoods satisfies

```math
 \max(H_x-H_{x'})-\min(H_x-H_{x'})\ge2.
```

All such pairs are already witnessed. A pair for which the difference is constant has identical neighborhoods, as seen by subtracting the $`P_i`$ entry from the $`M_i`$ entry at every $`i\in S`$. We treat these twins at the end.

At a full visit to $`i`$ order its neighbors in $`X`$ by any linear extension of the strict coordinatewise order (weak in every entry, strict in at least one) on the vectors

```math
 H_x-P_i(x)\mathbf1 .
```

Indeed suppose $`x,x'`$ are neighbors of $`i`$ and the range of the difference is one. After the normalization displayed above the differences take values zero and one, or zero and minus one, since the $`P_i`$ entry is zero. In the first case $`x'`$ goes before $`x`$, attaining minus one in the normalized difference during the visit. In the second case $`x`$ goes before $`x'`$, attaining one. In either case this makes the range at least two.

All these orders are feasible simultaneously with the requirements involving $`T`$. On the neighbors of a full visit only tight edge inequalities at the start can prescribe the order of their moves. Along any path of these constraints the inequality between the endpoints is tight for the original costs, since the starting values there are the original ones and the triangle inequality applies. For two distinct nonadjacent neighbors $`v,w`$ the inequality is never tight. Indeed

```math
 c(v,w)+c(i,v)-c(i,w)\le1
```

by the triangle through $`i`$ and adjacency of $`v,i`$. The expression with $`v,w`$ swapped also is at most one and the sum is two, so both slacks are one. Hence no such path joins two distinct neighbors in $`X`$ or goes from one in $`X`$ to one in $`T`$. The extra comparisons cannot produce a cycle. Use a topological order between the two moves of $`i`$.

Finally, for each class of members of $`X`$ with the same neighborhood, retain just one representative in the word. Replace its occurrences by permutations of the class, reversing the first permutation on subsequent occurrences. There are at least two occurrences. Different classes and outside vertices have the same two-letter projections as their representatives, while no pair in a class alternates. This proves the theorem.

## Checks and limitation

[check_independent.py](check_independent.py) checks the hypotheses and the actual projected words on all forward arc sets of orders three through five and the first 160 [fixed samples](check_schedule.py) at each order six through nine, filtering for semi-transitivity. It tests independent sets of at least two nonisolated vertices. The 8,100 words included 2,348 cases with a comparable pair in $`X`$, 3,059 with disjoint neighborhoods, 5,711 with a nonempty inserted tour and 246 using a coordinate of three.

The test for disjoint neighborhoods can fail. On the directed paths $`0\to1\to2\to4`$ and $`0\to3\to5`$ with no other edges, take $`X=\{2,3\}`$. In the order $`0,1,4,5`$ on $`S`$ the first entries for the two vertices are $`(0,0,1,1)`$ and $`(0,1,2,1)`$. Their differences have range one even after including the second entries. This limits the criterion and gives no lower bound on representation number.

Written partial result for [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026. No independent review or Lean verification.
