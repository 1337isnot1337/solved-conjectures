# Prescribing the two turns next to a degree-two vertex

Partial obstruction for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296), eg15 for Cinna Davis, 12 December 2026. The local theorem uses a [finite check](check_defect_turns.cpp) adapted from [eg01's short odd cover search](https://github.com/1337isnot1337/solved-conjectures/blob/275d99a904101e271a5bc4a531eedda52a49d07d/research/erdos-gyarfas-conjecture/ODD-EDGE-COVERS.md). No independent mathematical review or Lean verification. See the [source screen](THREE-NEIGHBOR-SOURCES.md).

## The alternative

Take $`H`$ of minimum order among all nonempty finite simple graphs of minimum degree at least two with at most one vertex of degree two and no simple cycle of length $`D=2^k`$, $`k\ge2`$. Use a fresh power at each occurrence. This is the comparison from [Ducoffe and Dumitru, Theorem 4.2](https://arxiv.org/pdf/2609.28594v1#page=6). If a degree-two vertex $`q`$ occurs, identifying it across two copies produces a graph of minimum degree at least three with no such cycle, since every simple cycle stays in a single copy. The minimum here can be smaller than the [unrestricted minimum for degree at least three](THREE-NEIGHBOR-REPAIR.md).

Suppose $`q`$ occurs. Write $`s,t`$ for its neighbors. Both have degree three, since otherwise deletion of $`q`$ leaves at most one degree-two vertex in a smaller graph. Call a pair of edges incident at a vertex a turn, and call a cycle of length 3, 5 or 9 short. At each of $`s,t`$ the **away turn** consists of the two edges avoiding $`q`$.

**Theorem.** At least one of the following holds.

* Some vertex within distance ten of $`q`$ has degree at least four.
* An away turn at $`s`$ or $`t`$ lies on no short cycle and lies on a simple cycle of length $`D+1\ge17`$.
* Some edge incident with a vertex within distance six of $`q`$ lies on no short cycle and lies on a simple cycle of length $`D+1\ge17`$.

In particular the last two alternatives give a cycle of length $`D+1\ge17`$ meeting the radius-six ball. An edge can have a short witness while a prescribed turn containing it has none.

## Comparison proofs

Every edge lies on a triangle or a cycle of length $`D+1`$. For a nontriangle edge, contraction loses no incidence elsewhere. Its image has degree at least three even if the edge uses $`q`$. The smaller graph must contain a $`D`$-cycle. It uses the image with edges from opposite preimages, since otherwise it was already a cycle of $`H`$. Lifting adds one edge.

Write $`a,b`$ for the other neighbors of $`s`$. The following arguments also apply with $`s,t`$ interchanged.

1. If $`ab`$ exists, the away turn lies on a triangle. Otherwise delete $`q,s`$ and join $`a,b`$. Only $`t`$ can have degree two. If it is one of $`a,b`$, it loses two incidences and regains one. A forced $`D`$-cycle uses the new edge, so replacing it by $`a,s,b`$ gives a $`D+1`$ cycle on the away turn.
2. If $`ab`$ is absent, delete $`q,s`$ and **identify** $`a,b`$ instead. They have no residual common neighbor by square exclusion. The merger has degree at least three, including when $`a=t`$ or $`b=t`$. Again at most one bivalent vertex remains. A forced $`D`$-cycle opens to an $`a,b`$ path, giving a cycle of length $`D+2`$ on the away turn.
3. If $`a\ne t`$, delete $`q,s`$ and join $`a,t`$. They were nonadjacent by square exclusion. Only $`b`$ can be bivalent, with the same conclusion if $`b=t`$. Replacing the forced new edge by $`a,s,q,t`$ gives a $`D+2`$ cycle on the turn from $`a`$ to $`q`$ through $`s`$.

Thus every turn at either neighbor between nonadjacent endpoints has a $`D+2`$ witness. Every edge incident to either neighbor lies on some such witness, even when that neighbor belongs to a triangle. Indeed a square-free graph has at most one adjacent pair among the three neighbors of a cubic vertex. Parts 1 and the edge argument suffice for the odd-cycle alternative.


## Local obstruction by exhaustion

In any simple graph without cycles of lengths 4, 8, 16 or 32 assume that

* $`q`$ has degree two, all other vertices at distance at most six have degree three, and no vertex within distance ten has degree greater than three,
* every edge meeting the radius-six ball has a short witness, and
* both away turns have short witnesses.

These conditions are inconsistent. Together with the comparison proofs this gives the theorem.

Here is the exhaustive branching argument. Keep a displayed subgraph $`J`$ with an injective embedding in a putative host. Initially show one short cycle through $`q`$, numbered zero. This includes both of its neighbors. The displayed minimum degree is two. Vertex zero is saturated permanently. Call other displayed degree-two vertices open. To force an extension, pick an open pivot $`x`$ within displayed distance six of zero. Its undisplayed third edge in the host lies on a short cycle $`C`$. If $`x`$ neighbors zero, choose $`C`$ through the away turn. In this case the other displayed edge used by $`C`$ cannot go to zero. The search gives these pivots priority. No assumption on the order of the other pivots is needed.

Enumerate the path of $`C`$ from $`x`$ starting with the third edge and ending at a displayed neighbor of $`x`$, omitting the closing edge. Its length is 2, 4 or 8. Every vertex on $`C`$ has host distance at most $`6+4=10`$ from zero. The path splits into old edges and new paths between old vertices with all interior vertices fresh. A new path can be a single edge. Its endpoints must be open and can be used only while their degrees allow it. Every newly encountered interior vertex has degree two within this extension. Enumerating lengths and old endpoints suffices, since fresh vertices can be named in order. No old vertex can repeat. A chord in the host can stay undisplayed. These rules include the actual extension under any embedding.

Reject each new path of length $`a`$ if its endpoints already have a simple path of length $`4-a,8-a`$ or $`16-a`$ when positive. In the code `paths` records exactly these prohibitions by shifting a mask one place per old edge. For 32, after a full candidate extension, look for a complementary path of length $`32-a`$ for each new path. Its internal vertices must avoid the interior of the new path, because those vertices have degree two and following that path between the endpoints would have length $`a\le8`$. The two halves of the complementary path must meet at their common midpoint only. The search stores left halves without the midpoint in their visited masks and tests disjointness against right halves including it. Each half avoids the opposite endpoint.

A pivot list can stop as soon as its size reaches that of a previously completed list. The search descends only through a completed list. If there is no eligible pivot or a size limit would be exceeded, the program aborts. Thus normal termination means every leaf has an eligible pivot with zero extensions, contradicting the embedding. A display of at most 70 vertices in this run imposes no bound on the order of the host.

Run the [checker](check_defect_turns.cpp) with a compiler supporting unsigned 128-bit integers.

```sh
g++ -O3 -std=c++20 check_defect_turns.cpp -o /tmp/check_defect_turns
/tmp/check_defect_turns
```

```text
seed nodes leaves max_vertices max_depth max_pivot_distance
3 9784 6321 56 12 6
5 7311 4911 61 16 6
9 18181 13115 70 15 6
```

The two forms of the search tested on homelab agreed on these counts. The faster development version deferred checks across separate new paths to the end of each proposed cycle and used a distance bound after joining all open vertices into a clique. They shared the same branching method.

## Shared edge at two scales

Assume the radius-ten ball has no high vertex and $`q`$ lies on a short cycle. The long witness in the theorem can be chosen to overlap a short cycle along an edge.

If an away turn misses every short cycle, any short cycle through $`q`$ uses the $`q`$ edge at the corresponding neighbor and one edge of the away turn. Every $`D+1`$ witness for that turn uses the latter edge. Otherwise follow the embedding argument starting from the short cycle through $`q`$. At each selected pivot with a short witness for the missing edge, a compatible branch is available. Finite exhaustion therefore forces some selected pivot within distance six whose third edge has no short witness. The two displayed edges there already belong together to a short cycle, since the display is a union of such cycles and that pivot is bivalent in the display. Every $`D+1`$ witness for the third edge shares exactly one of the two edges at the pivot with every short cycle through the pivot.

This is the boundary argument of [eg01](https://github.com/1337isnot1337/solved-conjectures/blob/275d99a904101e271a5bc4a531eedda52a49d07d/research/erdos-gyarfas-conjecture/ODD-EDGE-COVERS.md#a-forced-intersection-between-scales) with the prescribed turns at the two neighbors. Further components of the intersection away from the pivot are possible.

## Why radius five falls short

For the local obstruction alone the radius six cannot be reduced to five even if **every** edge has a short witness. Form the union of the following cycles by identifying equal labels.

```text
0 1 2
1 2 5 4 3
3 4 6
4 5 7 8 9 10 11 12 6
4 5 7 13 14 15 16 12 6
7 8 13
8 9 10 11 12 16 15 14 13
9 10 11 18 17
14 15 16 20 19
```

At zero the two away turns lie on the second displayed cycle. Besides zero the only bivalent vertices are 10, 15, 17, 18, 19, 20, all at distance six. Counting simple cycles by minimum vertex and choosing the direction with smaller second than last vertex gives the following nonzero counts.

```text
length   3  5  6  7  9 10 11 12 13 14 15
count    3  3  2  1  3  9 11 11 12  8  2
```

This example fails the degree hypothesis for the conjecture. A genuine minimum can have high vertices or have long odd witnesses. Neither is excluded here.
