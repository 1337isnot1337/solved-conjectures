# The mixed case gives a circulation

[ProofAtlas 407](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-edge-reconstruction-conjecture)
· [Issue 2444](https://github.com/1337isnot1337/solved-conjectures/issues/2444)
· [First layer and path equation](README.md)

Keep the notation and hypotheses of the first-layer argument.
Write $T$ for the vertices with exactly $d$ neighbors outside $L$,
excluding $L$ itself. Call a vertex of $T$ single if it has exactly
one neighbor in $L$. Every edge of $T$ has at least one single end.

Let $b$ be single, with low neighbor $a$. Here low means in $L$.
There is at most one neighbor $c$ of $b$ in $T$ that misses $a$.
If such a $c$ has $s\ge2$ low neighbors, its $s$ low neighbors
and $a,b$ support a directed circulation of alternate completions.
In particular, the given completion participates in a directed
cycle on at least three vertices.

## Uniqueness

Delete $bc$. If $c$ has just one low neighbor, then the path proof
gives all twelve orders. In particular the replacement of $bc$ by
$ac$ occurs. If $c$ has at least two low neighbors, then the two
endpoint degrees in the card are $d$ and $d+s-1$. The new low
vertex $b$ is adjacent to $a$, so one of these two must be promoted.
An alternative that promotes $a$ leaves $b$ low. It must restore
$c$, since $a$ misses $c$ and all $s$ low neighbors of $c$ remain
low. An alternative that promotes $b$ must also restore $c$,
giving the original edge. Thus the opposite type uses $ac$.

In that replacement $b$ enters $L$ and $a$ leaves it. Any second
neighbor of $b$ in $T$ missing $a$ would lose a neighbor outside
the low set and gain none. This contradicts the first-layer bound.

## Signed completions

Suppose $s\ge2$. Let $U$ consist of $a,b$ and the $s$ low neighbors
of $c$. Among these vertices only $ab$ is present, since $b$ is
single and the low set is independent. Each has exactly $d-1$
neighbors outside $`U\cup\{c\}`$. None of those neighbors is low.

Keep the exterior and all edges between $U$ and vertices other
than $c$ outside $U$ fixed. For distinct $i,j$ in $U$, use the edge
$ij$ within $U$ and join $c$ to every member of $U$ except $j$.
Write $F_{ij}$ for the signed weight $f$ from the
[card counting identity](README.md#the-signed-equation-on-paths)
of this graph. In particular $F_{ba}\ne0$.
Whenever the weight is nonzero, $i$ is single, $j$ is low and
$c$ still has $s$ low neighbors. The edge replacement above applies
to $ic$ and gives
```math
 F_{ij}+F_{ji}=0.
```
Indeed these are the only possible completions of this card in
either type, including the original. Applying the argument to
either nonzero entry also covers the case when one starts with a
zero entry.

For fixed $j$ with some $F_{ij}\ne0$, delete $ij$. Vertex $j$ now
has degree $d-1$, so it must receive the added edge. Its partner
must have current degree $d$. The vertex $c$ has $s+1$ neighbors
of current degree $d$, namely all of $U$ except $j$. At least
one must be promoted by the first-layer bound. Thus the signed
equation for this card gives
```math
 \sum_{i\in U\setminus\{j\}}F_{ij}=0.
```
The equation also holds for a zero column.

Direct an arc from $i$ to $j$ with weight $F_{ij}$ whenever this
entry is positive. Skew symmetry and the zero sums give conservation
at every vertex. Every positive arc lies on a directed cycle.
Otherwise the vertices reachable from its head have positive inflow
and zero outflow. A two-cycle is impossible by skew symmetry.
All nonzero weights have the same absolute value, since reversal of
the arc exchanges the two types and negates the weight.

This treats the mixed edge for which $a$ misses $c$. When $a$ sees
$c$, promoting $a$ can itself compensate for the lost degree of $c$.
The next step handles this by changing the deleted edge.
A circulation alone gives no contradiction.

Written partial result, 14 December 2026. Direct checks only.
No independent review, priority claim or Lean verification.

## Passing a shared attachment to the other graph

In fact the shared case reduces to the unshared one if we may
switch members of the hypothetical equal-deck pair. Suppose $a$
is adjacent to $c$ as well as $b$. Then $c$ has at least two low
neighbors by the [common-neighbor exclusion](README.md#an-edge-in-the-second-layer).
Write $s$ for their number.

Delete $ac$. In the opposite completion the deficient $a$
must receive the edge, but it cannot be joined back to $c$.
The other endpoint has current degree $d+s-1>d$. Consequently
the low set in the opposite completion is exactly the original
one. The vertex $b$ remains single with low neighbor $a$, and
$c$ has lost one low neighbor and one unit of degree. Its degree
outside the low set remains $d$. Thus $bc$ is still an edge
in the second layer, but $a$ now misses $c$.

For $s=2$ this gives the four-path case. For $s>2$ it gives the
circulation above with $s-1$ low neighbors at $c$. Hence if either
second layer has an edge, **at least one member of the pair**
has an unshared configuration subject to the
[spectral restrictions](RESOLVENT.md). This transfer need not
preserve the comparison graph or the isomorphism type.
