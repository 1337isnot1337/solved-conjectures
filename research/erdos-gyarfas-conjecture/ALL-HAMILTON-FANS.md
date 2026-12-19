# All longest-path endpoint fans can miss every power of two

[Issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296) · eg04 · 12 December 2026 · [Background](ENDPOINT-ROTATIONS.md) · [Checks and literature](ENDPOINT-ROTATIONS-AUDIT.md)

**Scope.** This is a limitation of a proposed proof strategy for the Erdős–Gyárfás conjecture. The graphs below contain 16-cycles. The conjecture remains open here.

For an ordered path $p_0,\ldots,p_m$, its initial fan consists of the cycle lengths $j-i+2$ for pairs $1\le i\lt j\le m$ with $p_i,p_j$ adjacent to $p_0$. The terminal fan is the initial fan of the reverse path. A dyadic length is $2^k$ for $k\ge2$.

**Theorem.** For every power of two $t\ge16$ there is a finite simple 3-connected cubic Hamiltonian graph of order $126t$ with the following properties.

* There is no four-cycle or eight-cycle. Every edge belongs to a cycle of length $2^k+1$ for some $k\ge1$.
* For **every** longest path, both endpoint fans contain no dyadic length.

This rules out using even the union of all rotation components, with either endpoint and every choice of initial path, to force a dyadic length in these fans under the stated hypotheses. It does not rule out using other cycles, other path lengths or stronger minimality conditions.

[Derek Zeng's suggested test](https://github.com/derekszen/erdos-64/blob/cec563dd81a1c72563b47f01e3b460fa3d07da43/research/proof-attempts/longest-path.md) led to this question. [EvanDashRust's earlier barriers](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/reviewer/findings.md) already include all longest paths in examples with a bridge or cut vertex, and single rotation components in 3-connected examples. The odd-cycle condition is from [Ducoffe–Dumitru, Lemma 2.1](https://arxiv.org/abs/2609.28594v1).

## The finite part of the argument

Let $F$ be the path on $0,\ldots,20$ in that order with these ten extra edges.

```text
0-2  20-6  7-3  4-9  1-13  14-19  18-12  11-15  17-8  16-5
```

Its ports $0,10,20$ have degree two, all other vertices degree three. Call 0 the marked port. We use the following finite facts, checked by `check_fan_block` in the [standard-library program](check_endpoint_rotations.py).

1. Adding one vertex adjacent to all three ports gives a 3-connected graph. Inside $F$ there is no four- or eight-cycle and every edge lies on a cycle of length 3, 5, 9 or 17.
2. Between any two ports the minimum path length is five, and all lengths from 5 through 19 occur. There is a spanning path between ports exactly when one of them is 0.
3. For every spanning path of $F$ starting at a port, the terminal fan has no dyadic length.
4. Take two disjoint paths covering $F$, each starting at a different port, say $a,b$. Singletons are allowed. Call the path starting at $a$ the first path, ending at $e$. Suppose one of $a,b$ is 0 **or** the second path ends at 0. For every two neighbors of $e$ in $F$ on the *same* path of this pair, their distance along that path plus two is not dyadic.

For item 4 one can join $a$ to $b$ by a temporary edge. Traverse the second path in reverse, cross the temporary edge, then traverse the first path to $e$. The program enumerates precisely these spanning paths using the temporary edge, with both directions of that edge permitted. When the temporary edge is $10,20$, it requires the start to be 0. The edge is absent in $F$, and the fan test uses neighbors in $F$ only. The three counts for temporary edges $(0,10),(0,20),(10,20)$ respectively are 1492, 1492 and 80. The ordinary counts from ports $0,10,20$ are 80, 58 and 58. Since path distances in a single piece are at most 20, the only relevant dyadic lengths in these finite tests are 4, 8 and 16.

A 16-cycle in $F$ is

```text
0 1 13 12 18 17 16 15 14 19 20 6 5 4 3 2 0
```

## Assembly

Make a cubic base $K$ from $t$ disjoint six-cycles called levels, indexed modulo $t$. In level $i$ write the cycle as

```math
B_{i,0},W_{i,0},B_{i,1},W_{i,1},B_{i,2},W_{i,2},B_{i,0}.
```

The matching $M$ joins $B_{i,j}$ to $W_{i+1,j}$ for every $i,j$. All other edges are called unmarked. Replace each vertex of $K$ by a copy of $F$. Use its marked port for the edge of $M$ and its other two ports, in either bijection, for the two unmarked edges. Write $G$ for the result. It is simple, cubic and has order $6t\cdot21$.

The base is 3-connected. If two vertices are removed in different levels, all levels remain connected and there is still a link between every pair of consecutive levels. With both removals in one level, each surviving vertex there still has its link to the connected remainder. The argument covers fewer removals too. To see that the replacements preserve 3-connectivity, if both removals are inside one copy, its surviving components each have access to at least one surviving port by item 1. The rest is connected since deleting the corresponding base vertex leaves the base connected. If each copy loses at most one vertex, every copy stays connected by item 1 and at most two base edges are lost. A 3-connected graph is 3-edge-connected.

There is a Hamilton cycle in $K$ alternating $M$ with unmarked edges. Use the unmarked steps $W_{i,j}$ to $B_{i,j}$ at all but one level, and $W_{i,j}$ to $B_{i,j+1}$ with the second index modulo three at the exceptional level. Each round advances the second index once. Item 2 lifts the cycle to a Hamilton cycle of $G$.

A simple cycle meeting multiple copies uses exactly two external edges at each visited copy, by parity and the three available ports. It projects to a simple cycle in $K$. If the latter has length $b$, its lifts have length at least $6b$, and contain all lengths from $6b$ to $20b$ by item 2. Thus these cycles avoid 4 and 8. Every external edge belongs to some such lift of length $2^k+1$, since it is on a base cycle and the least power of two at least $6b$ is less than $12b$. Item 1 handles the remaining edges and cycles.

## The order of visits

Every longest path is spanning. Orient one arbitrarily and record the copies in order, once per maximal visit. This gives a trail $W$ in $K$ with no repeated edge. Number its visits from zero, with first copy $X$ and last copy $Y$. Every copy other than $X,Y$ is visited once, since two internal visits would need four distinct external edges. Such a copy is traversed between its marked port and one unmarked port by item 2. Thus the trail alternates marked and unmarked edges at all those visits.

A copy containing only one endpoint is visited once or twice. In the latter case all three of its external edges are used. If $X=Y$ it is visited twice with two external edges in total, and the remaining visits use all other copies once.

We record two consequences about visit indices. They use only the base and the compulsory marked edges.

**Return to the initial copy.** If $X$ recurs at index $j$, then $j$ is within two of one of $2t,4t,6t$.

On a segment alternating at its internal visits, all marked steps change level in the same direction. Indeed, $K$ is bipartite with parts $B,W$, and the departures on all those steps have the same color. So a return to the same level requires a multiple of $t$ marked steps.

If $X=Y$ then $j=6t$. Otherwise, if the first return has only ordinary internal visits, the return has even positive length by bipartiteness. Exactly half its edges are marked, so its length is a positive multiple of $2t$.

The remaining order is $X,Y,X,Y$ with possibly other visits in the three gaps. Viewed from $X$ to $Y$ the three segments are internally disjoint odd paths, since there are $6t+1$ edges in the trail and $X,Y$ are in opposite parts. They alternate at internal vertices. One starts and ends marked, and the others start and end unmarked. Write their lengths as $2a+1,2b+1,2c+1$, respectively. Then

```math
a+b+c=3t-1,\qquad a+1\equiv-b\equiv-c\pmod t.
```

For the congruences, viewing all three paths from the same end, the first path has $a+1$ marked steps in one direction, while the other two have $b,c$ in the opposite direction. Their level changes agree modulo $t$. Substituting in the sum gives $b\equiv c\equiv0$ and $a\equiv-1$ modulo $t$. A sum of two segment lengths is therefore 0 or 2 modulo $2t$. The value 2 itself would require two distinct parallel edges, impossible. This proves the return assertion.

**An unused edge from the initial copy.** Suppose a base edge from $X$ to $Z$ is unused. Every occurrence of $Z$ has index within one of $2t,4t,6t$. When $X=Y$, its index is also this close to one of these three numbers when counted from the other end.

First, if the unused edge is marked, its other end cannot be ordinary or visited twice using three external edges. It must be a distinct final copy visited once. In this case $X$ also occurs once, and $Z$ has index $6t-1$.

Otherwise $Z$ is on the initial level. If $X=Y$, the whole trail alternates at its internal visits, so a visit to this level has index 0 or $\pm1$ modulo $2t$. This holds from either end. The index cannot be 0 or 1 from either end since $Z\ne X$ and the edge is unused. The same reasoning works from the start if $X,Y$ are distinct and both visited once.

It remains to consider a single visit to $X$ and two to $Y$. Between the visits to $Y$ the trail alternates and returns in a multiple of $2t$ steps by the preceding even-return argument. Its total length is $6t$, so the first visit to $Y$ also has index a multiple of $2t$. Up to that visit the trail alternates. Hence that visit is on the initial level too. The two alternating stretches each start on that level at an index divisible by $2t$. Every visit to $Z$ once again has index 0 or $\pm1$ modulo $2t$, and its index exceeds one.

## Finishing the fan check

Consider two neighbors of the initial path endpoint. When both lie in one visit to $X$, items 3 and 4 apply. To justify item 4 if $X$ occurs twice, join the two pieces at the ports used on leaving and reentering $X$. For $X=Y$ at least one of those ports is 0, since the other end of its marked edge is ordinary and requires it. For $X\ne Y$ all three external edges of $X$ are used. If the two chosen ports omit 0 then the second visit exits through 0. These are exactly the alternatives in item 4.

For all remaining pairs the difference between the two neighbors' visit indices is within three of one of $2t,4t,6t$.

* If the neighbors are in different visits to $X$, use the return assertion.
* If one neighbor uses an unused base edge, use the unused-edge assertion, counting from the visit to $X$ containing the other neighbor. That visit is first or, when $X=Y$, last.
* If one neighbor is reached on a used external edge, the first visit is a singleton and that neighbor is the next vertex of the path, in visit 1. Every other neighbor lies in the second visit to $X$. Apply the return assertion and allow the extra step.

There cannot be two external neighbors of a single vertex of $F$. For vertices in visits at distance $d$ indices apart, their distance on the path differs from $21d$ by at most $42+20$. Indeed, the total loss compared to allowing 21 vertices at every visit is at most 42, since there are at most two extra visits. The two offsets within their respective visits differ by at most 20. Thus the fan length, including its two extra edges, is within

```math
3\cdot21+42+20+2=127
```

of $42t,84t$ or $126t$. For $t\ge16$ the first two windows lie strictly between $32t$ and $64t$, and $64t$ and $128t$, respectively. The third lies above $64t$ and the graph has only $126t$ vertices. All these fan lengths avoid powers of two. Reversing the path proves the assertion at the other end as well.

The computation concerns only the fixed 21-vertex block. The argument for arbitrary $t$ is written. The [audit](ENDPOINT-ROTATIONS-AUDIT.md) records the checks and scope limits.
