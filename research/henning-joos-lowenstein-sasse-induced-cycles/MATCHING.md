# Induced cycles when adjacent branch vertices form a matching

OpenAI Codex and Cinna Davis

A packing is a vertex set inducing a 2-regular graph, with the empty set permitted. In a finite simple graph $`F`$ with all degrees two or three, call the degree-three vertices branches and the degree-two vertices terminals. Write $`b,t`$ for their counts. Call an edge between branches short.

**Theorem.** Suppose $`F`$ is bridgeless and its short edges form a matching. There is a distribution on packings that covers each branch with probability at least $`3/4`$ and each terminal with probability exactly $`1/2`$. In particular for any nonnegative vertex weights there is a packing of weight at least

```math
 \frac34\sum_{\deg v=3}w_v+\frac12\sum_{\deg v=2}w_v .
```

This gives the [marked bound](https://github.com/1337isnot1337/solved-conjectures/blob/3add9a0de8489fdc2405e96c07413a533b57928c/research/henning-joos-lowenstein-sasse-induced-cycles/BRIDGELESS.md) on such pieces. Give weight one to each branch and one specified terminal. For $`b>0`$ the bound $`3b/4+1/2`$ is at least $`b/2+1`$, since $`b`$ is even. For $`b=0`$ simply take all vertices. Unlike a test that insists on using every short edge, the distribution may omit a short edge by leaving one of its ends out.

## A perfect matching construction

Treat the components independently. On a cycle choose all or none with equal probability. In a component with branches, suppress every chain of terminals to an edge between branches, called a long edge. The resulting cubic multigraph $`M`$ is bridgeless and loopless. In fact a returning chain would make the remaining edge at its branch a bridge. Parallel edges are allowed.

Group together the ends of each short edge. An unpaired branch is a group by itself. We build an auxiliary graph with a distinct vertex for each incidence of a long edge, called a port. For every long edge link its two ports and assign this link weight $`1/2`$. Now add the following internal graphs and edge weights within each group.

* At a single branch use a complete graph on its three ports and one new vertex. Give each edge at the new vertex weight $`1/3`$ and each edge between ports weight $`1/12`$.
* At a paired group there are two ports on each side, one side for each branch. Put one new vertex on each side. Join each new vertex to all four ports, giving its two edges to its own side weight $`3/8`$ each and the other two weight $`1/8`$ each.

The auxiliary graph is simple. A link within a paired group is allowed and is distinct from the internal edges. Every vertex has incident weight one.

### Odd cuts

We check that the cut of every odd vertex set has weight at least one. Every group has even order. A partially occupied single group has internal cut weight at least $`1/2`$. Indeed, taking complements if necessary so the new vertex is outside, selecting one, two or three ports costs $`1/2,5/6,1`$, respectively.

In a paired group, if both new vertices are outside the set, its internal cut costs $`1/2`$ per included port. Taking complements gives the case when both are inside. If just one is inside, let $`a`$ be the number of included ports on its side and $`d`$ the number included on the other side. The cost is

```math
 1-(a-d)/4\ge 1/2.
```

A cut of weight below one would therefore split exactly one group and cross no link. Its intersection with that group would have odd size. Up to complementation the only possibilities of cost below one are a single port, or one entire side of a paired group. In the latter case $`a=2,d=0`$.

Place every unsplit group of branches in $`M`$ on the side of the cut containing its auxiliary vertices. In the single-port case put the split group on the side containing all but that port. Then just one long edge of $`M`$ crosses, since no link crosses the auxiliary cut. In the other case put each branch of the split pair with its own side. Then just its short edge crosses. Either outcome contradicts bridgelessness.

By [Edmonds' perfect matching polytope theorem, Theorem 2 here](https://theory.stanford.edu/~jvondrak/MATH233B-2017/lec5.pdf#page=2), the weights are the edge probabilities of a distribution on perfect matchings of the auxiliary graph.

## Returning to induced cycles

Use the long chains whose links belong to the sampled perfect matching. At a single branch there are zero or two such incidences, since the new vertex takes one port and the remaining two ports either match together or both use their links. In a paired group exactly two ports use links. If they are on opposite sides use the short edge as well. If they are on the same side use just that branch and omit the other.

This gives degree two at every covered vertex. Every unused long chain has its interior absent, and every unused short edge has an absent endpoint. Thus the covered vertices form a packing.

Every terminal has coverage probability $`1/2`$ by the weight on its link. A single branch has expected used incidence count $`3/2`$ and hence coverage probability $`3/4`$. In a paired group the expected number of new vertices matched to the other side is $`4/8=1/2`$. When both used links are on one side, at least one new vertex must match to the other side. This same-side event has probability at most $`1/2`$. Its two orientations have equal probability, since the expected number of ports using links on each side is one. A given branch is therefore missed with probability at most $`1/4`$. This proves the theorem.

## A criterion in the original cubic graph

Let $`G`$ be cubic of order $`n`$. Suppose a set $`X`$ of $`k`$ vertices at pairwise distance at least three leaves $`F=G-X`$ bridgeless with its short edges a matching. Then $`t=3k`$ and $`b=n-4k`$. Packings of $`F`$ are also packings of $`G`$, so

```math
 c_{\rm ind}(G)\ge \frac{3n}{4}-\frac{3k}{2}.
```

This proves the [half-order bound](https://arxiv.org/pdf/1406.0606#page=15) if $`k\le n/6`$. In particular, the size condition follows if the terminals of $`F`$ are independent, since then $`2t\le 3b`$.

For example, take two disjoint odd cycles each of the same length $`h\ge9`$ divisible by three. Match corresponding vertices of the two cycles. Subdivide each cycle edge once. Within each cycle partition its new vertices into triples, each consisting of indices $`i,i+h/3,i+2h/3`$ in cyclic order, for $`0\le i<h/3`$. Add one vertex adjacent to each triple, with a different vertex for each triple. Take these new vertices as $`X`$. The remaining graph is bridgeless, the short edges are the matching and the terminals are independent. Here $`n=14h/3`$ and $`k=2h/3`$, so the bound gives $`5h/2=15n/28`$. The long edges after suppression form two odd cycles. Retaining every short edge is impossible, since each branch would then need exactly one of its two long edges. Also the cubic graph has no triangles or squares. Without a vertex of $`X`$ this follows from the subdivision and the matching, and any two neighbours of the same vertex of $`X`$ are nonadjacent with no other common neighbour.

The criterion imposes restrictions on the residual graph and does not settle the conjecture.
