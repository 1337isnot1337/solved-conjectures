# Clique saturation under a maximum degree bound

OpenAI Codex and Cinna Davis, 27 December 2026.

A finite simple graph is $`K_k`$-saturated if it contains no $`k`$-clique but
adding any missing edge creates one. Let $`F_k(n,D)`$ be the fewest edges
in such a graph on $`n`$ vertices with maximum degree at most $`D`$.

**Theorem.** For every integer $`k\ge4`$ the core parameter of Alon,
Erdős, Holzman and Krivelevich satisfies

```math
 K_k(c)=2(k-2)\qquad (2/3\le c<1).
```

For each fixed $`k\ge4`$ and $`2/3\lt c<1`$,

```math
 F_k(n,\lfloor cn\rfloor)=2(k-2)n+O_{k,c}(1).
```

This proves [Conjecture 1 in the authors' paper](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=22)
with the common choice $`c_k=2/3`$. The distinction at the endpoint matters.
The first assertion includes $`2/3`$. The second uses strict inequality to
absorb a bounded degree error. We make no assertion that the threshold
is optimal.

## The core parameter

We recall the [authors' Definitions 1–4](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=7).
Put $`L=k-2`$. A $`k`$-pre-core consists of a graph $`G_0`$ and a family
$`\mathcal H`$ of distinct subsets of its vertex set with four properties.

1. $`G_0`$ contains no $`k`$-clique.
2. Each $`H\in\mathcal H`$ induces no $`(L+1)`$-clique.
3. For $`H,H'\in\mathcal H`$, the intersection $`H\cap H'`$ contains an $`L`$-clique, including when $`H=H'`$.
4. For each $`H\in\mathcal H`$ and each $`v\notin H`$, the set $`H\cup\{v\}`$
   contains an $`(L+1)`$-clique.

Assign nonnegative weights $`y_H`$ of sum one to these sets, with
$`\sum_{H\ni v}y_H\le c`$ at every vertex $`v`$. The infimum of
$`\sum_H |H|y_H`$ over such weighted pre-cores is $`K_k(c)`$.
Indeed the feasibility condition using fractional matchings in
[Definition 4](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=8)
is exactly the existence of these weights, by rescaling. That definition
allows pre-cores in place of cores. To see this directly, add edges to
$`G_0`$ as long as the first two properties persist. The last two persist
automatically. Adding any remaining missing edge would create a $`k`$-clique
or an $`(L+1)`$-clique within a member of $`\mathcal H`$. These are precisely
the two alternatives in the extra core condition.

## Three sets from ordered cycles

Write $`L=r_1+\cdots+r_m`$ with every $`r_i`$ equal to two or three. This is
possible for $`L\ge2`$, using one three if $`L`$ is odd.

Construct the **complement** $`J`$ of $`G_0`$. Its blocks, in order, are
cycles of lengths $`3r_1,\ldots,3r_m`$. In each block give the vertices
the labels $`A,B,C,A,B,C,\ldots`$ in cyclic order. Also write $`A,B,C`$
for the resulting three vertex classes, each of size $`L`$. Between blocks
put every edge from a vertex labelled $`A`$ in an earlier block to one
labelled $`B`$ in a later block. Put no other edges between blocks.

We verify three facts about independent sets in $`J`$.

**Two classes give exactly $`L`$.** Within a block of length $`3r`$ any two
classes induce a matching of $`r`$ edges. Thus they contribute at most $`r`$.
An entire single class is independent throughout $`J`$ and has size $`L`$.

**All three classes give at most $`L+1`$.** A cycle of length $`3r`$ has
independence number $`\lfloor 3r/2\rfloor=r+1`$ for $`r=2,3`$. To attain
$`r+1`$ in a block requires all three labels. Two blocks cannot both do
this, since the earlier one would supply an $`A`$ and the later one a $`B`$.

**Every vertex can be the only one of its class in a set of size $`L+1`$.**
Fix a vertex $`v`$ in one block. Number that cycle from zero starting at
$`v`$. Use positions $`0,2,4`$ for a six-cycle and $`0,2,4,7`$ for a nine-cycle.
These positions are independent, and only zero has the label of $`v`$.

If $`v`$ is labelled $`A`$ or $`B`$, take all vertices labelled $`C`$ in every
other block. If $`v`$ is labelled $`C`$, take all $`B`$ vertices in earlier
blocks and all $`A`$ vertices in later blocks. In the latter case no
selected $`A`$ in an earlier block can meet a selected $`B`$ in a later
one. In either case we gain one vertex in the block of $`v`$ and get
exactly $`r_i`$ in each other block, as required.

Now take

```math
 \mathcal H=\{A\cup B,\ B\cup C,\ C\cup A\}.
```

The first two facts give properties 1 and 2 for $`G_0`$. Each pair of
distinct sets intersects in a whole class, an $`L`$-clique in $`G_0`$,
giving property 3. The third fact gives property 4, including for a
vertex in either end block or in the only block. Every set has size
$`2L`$ and each vertex lies in exactly two sets. Weights $`1/3`$ therefore
give $`K_k(c)\le2L`$ for every $`c\ge2/3`$.

## The lower bound for the core parameter

We use Hajnal's clique inequality. For any nonempty family of maximum
cliques of size $`s`$, its union $`U`$ and intersection $`D`$ satisfy
$`|U|+|D|\ge2s`$. Start with one clique and add the others successively.
For a new clique $`Q`$, the set $`D\cup(Q\cap U)`$ is a clique since every
old common vertex is adjacent to all other vertices of the old union.
Consequently $`|D\setminus Q|\le |Q\setminus U|`$, which proves the
inequality by induction.

Fix a feasible family with $`c<1`$. Property 3 ensures that every member
contains an $`L`$-clique. In particular a single member cannot have weight
one, since each of its vertices would then have load at least one.

For any member $`H`$ of positive weight, the maximum cliques in $`G_0[H]`$
have size $`L`$. If $`|H|<2L`$, they all contain a common vertex by the
inequality. For every other positive-weight member $`H'`$, one such clique
is contained in $`H\cap H'`$. The common vertex therefore bears load one,
a contradiction. This proves $`K_k(c)\ge2L`$.

## Finite graphs

Use the graph $`G_0`$ before core completion. Add $`n-3L`$ vertices, independent
of one another, split as equally as possible among the three neighborhoods
in $`\mathcal H`$. Each new vertex has precisely its indicated neighborhood.
The resulting graph is $`K_k`$-free by properties 1 and 2. Every missing edge
between new vertices would create a $`k`$-clique by property 3, also for
two vertices with the same neighborhood. A missing edge from a new vertex
to an old one would do so by property 4. Complete the graph to a maximal
$`K_k`$-free graph by adding edges. Only old pairs can be added, since the
witnesses that forbid all other additions persist.

Thus each new vertex has degree $`2L`$. An old vertex sees at most
$`2(n-3L)/3+1`$ new vertices and at most $`3L-1`$ old ones. The maximum
degree is at most $`\max\{2L,2n/3+L\}`$. For each fixed $`c>2/3`$ and
sufficiently large $`n`$ this is at most $`\lfloor cn\rfloor`$. The edge count
is $`2L(n-3L)`$ plus at most $`\binom{3L}{2}`$.

For completeness, here is a direct lower bound with bounded error.
Write $`d=2L`$ and $`\eta=(1-c)/(8d)`$. In an eligible graph with fewer
than $`dn`$ edges let $`S`$ be the vertices of degree greater than $`\eta n`$.
Then $`|S|\le2d/\eta`$. For large $`n`$ all vertices of degree less than
$`2d`$ lie outside $`S`$.

Each such vertex $`v`$ has at least $`d`$ neighbors in $`S`$. Indeed, exclude
$`v`$, its neighbors, and the neighbors of each vertex in $`N(v)\setminus S`$.
At most $`2d+2d\eta n`$ vertices are excluded, leaving more than $`cn`$ for
large $`n`$. For every remaining $`w`$ the nonedge $`vw`$ has an $`L`$-clique
in its common neighborhood by saturation. This clique lies in $`N(v)\cap S`$.
There is no larger clique there, since adjoining $`v`$ would give a
$`k`$-clique. If $`|N(v)\cap S|<2L`$, Hajnal's inequality makes some vertex
common to all those cliques. It would be adjacent to every remaining $`w`$,
contrary to the degree bound.

For each vertex of degree less than $`2d`$, count its edges to $`S`$. For
every other vertex outside $`S`$, count half its degree. No edge is charged
more than once. The total is at least $`d(n-|S|)`$, proving the claimed
lower bound and finishing both assertions.
