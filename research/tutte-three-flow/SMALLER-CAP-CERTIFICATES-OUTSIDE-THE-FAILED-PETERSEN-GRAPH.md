# Smaller cap certificates outside the failed Petersen graph

Delete an induced three-vertex path from a quintic graph, retaining its eleven labeled exterior sockets. Assume there is a five-cycle of failed path reconnections. Its singleton socket and five socket pairs determine fifteen disjoint-end reconnections in a Petersen graph. **Each of the other 5,760 reconnections has flow count at least as large as the flow count of each of two distinct smaller quintic caps.** The witnesses depend only on the labeled sockets, so the bound holds for every exterior satisfying the five failures, with arbitrary multiplicities in its physical flow counts.

If the exterior is four-edge-connected and the original graph has minimum order among four-edge-connected graphs without a three-flow, all those smaller graphs have flows. The entire failure graph then lies in the single Petersen graph. In particular the original path must place the singleton on its middle vertex and must place two whole socket pairs on each end. This leaves fifteen possibilities regardless of the order of the original graph. If the failure graph has no pentagon, this argument supplies no corresponding restriction. [The five-cycle trace theorem](OVERLAPPING-QUINTIC-PATH-RECONNECTIONS-AND-THE-PETERSEN-GRAPH.md#a-five-cycle-determines-the-counts-on-its-inner-edges).

## The containment test

Number the sockets from zero through ten, with singleton $`z=10`$ and pairs $`P_i=\{2i,2i+1\}`$ for $`0\le i\le4`$. Normalize the sign at $`z`$ to be positive, and record the set $`N`$ of negative sockets. The physical rows belong to a family $`\mathcal R`$ of 90 four-element subsets of the ten paired sockets. This family contains all 80 choices of one socket from each of four pairs and all ten unions of two full pairs. The five-cycle theorem allows just five of the ten full-pair unions. Enlarging to all ten makes the test independent of the cyclic order of the pairs.

A three-wire cap is a matching $`W`$ of size three on the eleven sockets. Wire the members of each matching edge together and attach the other five sockets to one new quintic vertex. A row extends uniquely through the cap precisely when each wire has one negative socket. Indeed the total socket sign sum is zero modulo three, so the five unfused incidences already satisfy the new vertex equation. A row extends uniquely through the path with disjoint end sets $`A,C`$ of size four precisely when $`|N\cap A|\ne2`$ and $`|N\cap C|\ne2`$.

Write $`\mathcal B(A)`$ for the set of caps accepting some $`N\in\mathcal R`$ with $`|N\cap A|=2`$. Then every cap outside $`\mathcal B(A)\cup\mathcal B(C)`$ certifies the count inequality
```math
                         F_{A,C}\ge F_W .
```
For each physical row accepted by the cap, its full multiplicity contributes to the path. The same conclusion holds when reversal is counted separately. The cap replaces three vertices by one and preserves four-edge-connectivity whenever the exterior has it. Every cut splitting the exterior already has four edges there. The cut isolating the new vertex has five.

## The fixed finite calculation

There are $`\binom{11}{6}\cdot15=6,930`$ three-wire caps. For each four-socket end $`A`$, take the union of the cap sets of the rows with $`|N\cap A|=2`$. For each disjoint end pair remove these two unions from the set of all caps. This single set calculation gives the following distribution on all 5,775 unordered path reconnections.

| Certifying caps for the path | 0 | 2 | 5 | 8 | 10 | 13 | 14 | 20 | 27 | 64 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Number of paths | 15 | 960 | 960 | 120 | 960 | 480 | 960 | 600 | 240 | 480 |

The fifteen zero entries are exactly the paths for which both ends are unions of two of the five distinguished pairs. The verifier checks this equality of labeled sets as well as the distribution. Its inputs are the universal 90 rows, with no graph examples, search depth or order bound. The computation also recovers a certificate for any given path by retaining any bit in the complement of the two unions. [Exact cap-containment calculation](verify_petersen_cap_domination.py).

The two count bounds for a path apply separately, since the two caps may accept the same physical trace. The full fifteen-edge failure pattern is realized on a simple three-vertex-connected exterior with cyclic three-cuts. Its realization under four-edge-connectivity remains unresolved. The [direct uniqueness proof](ALL-FAILED-PATH-PENTAGONS-USE-THE-SAME-TEN-SOCKETS-AND-PAIRING.md) also identifies the singleton as an edge of a directed cut in every modulo-three orientation of every cap retaining that edge.

## A physical exterior with just one failed path

The same smaller caps cannot guarantee that the original failed path lies on any cycle. Fix two disjoint four-socket end sets $`A,C`$ and the three remaining middle sockets. For a projective ternary trace, choose its global sign so that the negative set $`N`$ is the minority. Ternary balance permits $`|N|=1`$ or $`4`$. A single negative restores every path. Take as the exterior support all four-negative rows failing this specified path, namely those with $`|N\cap A|=2`$ or $`|N\cap C|=2`$.

There are 216 such rows. Their labeled support determines the unordered pair of ends. Each end socket occurs in 81 rows and each middle socket occurs in 72. Among the end sockets, a pair in the same end occurs in 21 rows and a pair in opposite ends occurs in 27. These numbers follow from a single incidence formula. For a prescribed set of sockets with $`a,b,c`$ members in the first end, second end and middle, respectively, the number of rows containing it is
```math
 \sum_{\substack{0\le i,j\le 4\\ i=2\ {\rm or}\ j=2}}
    \binom{4-a}{i-a}\binom{4-b}{j-b}\binom{3-c}{4-i-j-c},
```
with out-of-range binomial coefficients zero. Every path has the same number of failing rows. The 216-row support could fail a second path only by equaling its failing family, which would determine the very same two ends. Thus precisely the chosen path fails.

Split $`A`$ into two pairs, $`C`$ into another two, and the middle into a fifth pair and singleton. The 216 rows contain the 80 one-active-pair rows of this partition. These already supply a flow against every cap having just one odd vertex with at least five edge-disjoint paths from that vertex to the sockets. Furthermore the entire 216-row support has a simple three-vertex-connected quintic realization with distinct socket owners. Hence even complete positivity on every alternative path is compatible with failure on the original path and with all such smaller-cap tests. As in the fifteen-failure realization, the construction uses cyclic three-cuts. [Cap extension for the 80 rows](OVERLAPPING-QUINTIC-PATH-RECONNECTIONS-AND-THE-PETERSEN-GRAPH.md#all-one-odd-vertex-caps-pass). [Physical realization theorem](THREE-VERTEX-CONNECTED-QUINTIC-REALIZATION-OF-EVERY-BOUNDARY-SUPPORT.md).
