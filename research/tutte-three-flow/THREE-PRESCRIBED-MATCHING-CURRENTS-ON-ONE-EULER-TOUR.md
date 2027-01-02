# Three prescribed matching currents on one Euler tour

Let $G$ be a finite four-edge-connected loopless quintic multigraph and $M$ any perfect matching. For any set of at most three edges of $M$ there is an Euler orientation of the ordinary edges of $G/M$ giving integer divergence of absolute value two at both original ends of every specified edge. In particular there is a ternary circulation nonzero on these edges and everywhere outside $M$. A single compatible Euler tour can retain all these nonzero currents. On allowing the choice of $M$, any nineteen prescribed physical edges can be covered simultaneously.

## The cut condition

Write $S$ for the marked matching edges. Contract $M\setminus S$ and delete $S$ to obtain the even multigraph $J$. Its marked endpoints are distinct vertices of degree four. Unmarked vertices have degree eight, with loops counted twice. Choose signs for the two ends of each marked pair, one positive and one negative. Give the ends prescribed divergences twice their signs and every other vertex divergence zero. For a shore $U$ write $b(U)$ for the sum of the signs on its marked vertices and $t(U)$ for its number of split marked pairs. The exact orientation criterion and the physical cut bound are
```math
2|b(U)|\le d_J(U),\qquad d_J(U)+t(U)\ge4 .
```
The second inequality holds on every nonempty proper shore by lifting to $G$. For the first, prescribing outdegree equal to half the sum of degree and prescribed divergence is integral. Assign every edge to one of its ends as tail, with those outdegree quotas. The bipartite assignment criterion requires the sum of quotas in each vertex set to be at least its number of internal edges. Applying it also to the complement gives the displayed condition, including for a disconnected $J$.

All cut widths in $J$ are even. A cut splitting zero or one pair causes no failure. A cut splitting two pairs can fail only at width two and then requires the signs on its two included ends to be opposite. Call this requirement a pair equation. A cut splitting three pairs can fail only at width at most four, and then excludes just one signing up to global reversal, the one putting all positive ends on one side. Call it a transversal witness.

## Tight two-pair cuts

Call a two-terminal shore tight when it contains one end of each of two different marked pairs and has ordinary boundary two. With at most three marked pairs, one side of every pair-equation cut is such a shore, since the third pair, if present, lies wholly on its other side. Conversely every tight shore imposes the corresponding pair equation. The two-element terminal sets of all tight shores form a matching after duplicates are discarded.

Indeed, if two such sets shared just one terminal, the intersection of their shores would be a one-terminal shore of width at least four. The union is proper, since it contains just three terminals and at least four are present. Its width is positive: with at most three marked pairs the physical cut bound and evenness give ordinary width at least two on every proper nonempty shore. Submodularity would then give a total width of at least six for two cuts of width two each.

Take the union of this matching on the terminals with the original prescribed matching. The union of two matchings consists of paths and even cycles, allowing coincident edges. Color it bipartitely. The two colors supply signs obeying all pair equations, as well as opposite signs on the original pairs.

If there is a tight shore $L$, this signing already works. Otherwise a violating cut $U$ would have to be a transversal witness with all three positive ends inside it. Exactly one of the two ends in $L$ is positive, so the intersection contains just one terminal and has width at least four. Submodularity gives
```math
d_J(U\cup L)\le d_J(U)+d_J(L)-d_J(U\cap L)\le4+2-4=2 .
```
The complement of the union contains exactly two negative ends from different pairs. It therefore has width at least two and is another tight shore. Its ends received opposite colors in the construction, a contradiction. With fewer than three marked pairs the pair equations are the only possible restrictions.

## Four transversal witnesses cannot coexist

It remains to treat three prescribed pairs without a tight shore. If every signing failed, choose a witness cut for each of the four signings up to simultaneous reversal. Label every vertex of $J$ by its four membership bits. The sum of the four widths equals the total Hamming distance between labels at the ends of the ordinary edges, with multiplicity. It is at most $16$.

The two ends of the same pair have label distance four. Ends from different pairs have distance two, since their relative signs agree twice and disagree twice among the four signings. Each of the six terminal labels consequently has a class containing just one marked endpoint. Its boundary in $J$ is at least four. An ordinary edge between two such classes contributes two to the sum of their boundaries and has Hamming length at least two. An edge leaving just one such class contributes one and has length at least one. The six boundaries therefore give total Hamming length at least $24$, a contradiction.

## Lifting to the original graph

The orientation can be found using at most four prescribed-outdegree tests, one per signing up to reversal. In each test start with any orientation and reverse a directed path from a vertex with excess outdegree to one with a deficit. If a surplus vertex cannot reach a deficit, its reachable shore has no outgoing edge, and its sum of quotas is smaller than its number of internal edges. This certifies infeasibility. Each successful reversal reduces total excess by one. [Constructive replay with tight cuts and quotient loops](verify_three_prescribed_matching_currents.py).

The two prescribed divergences on each marked pair cancel as integers, so contracting it gives an Euler orientation of $G/M$. At every pair the ordinary divergences of the two original ends are opposites, so the matched edge has a unique ternary current that cancels them modulo three. Every prescribed current is nonzero. The support-preserving conversion to a single tour applies to this orientation. That conversion can change the absolute integer divergence while retaining the nonzero ternary current. [Single-tour conversion](A-MAXIMUM-COMPATIBLE-PARTITION-CAN-FORCE-A-ZERO-ON-THE-MATCHING.md).

The constant edge vector $1/5$ belongs to the perfect matching polytope of $G$. The vertex equations hold by degree five, and every odd cut has odd width at least five. For nineteen prescribed physical edges or fewer, the expected number in a matching sampled from such a convex decomposition is at most $19/5$. Some matching meets the prescription in at most three edges. Applying the theorem to precisely those hits attains all the prescribed edges in the same circulation. The choice of circulation can depend on the entire prescribed set. [Edmonds' matching polytope theorem](https://doi.org/10.6028/jres.069B.013).

## Compressing a failed prescription to a smaller quintic graph

For a ternary circulation whose zeros may lie in the matching, there is a stronger bound. Any **thirty-four** prescribed physical edges are simultaneously nonzero. The following reduction works for a prescription of any size.

Fix a perfect matching $M$ and a nonempty subset $S$ of $k$ matching edges. Contract $M\setminus S$, retaining the marked edges. At each unmarked site of even degree split off its incident edges in pairs, preserving four-edge connectivity between every two remaining vertices. Lovász's complete splitting-off theorem gives this pairing. Remove loops at the eliminated site first, reserving the corresponding closed trails to be oriented separately. Iterating yields a four-edge-connected multigraph $L$ on exactly the $2k$ marked endpoints. All of these vertices retain degree five. They cannot have loops, since a loop would put their singleton cut below four. The prescribed matching $S$ is unchanged. Each other edge of $L$ represents a trail through contracted unmarked sites, edge-disjoint from the other trails. [Complete splitting-off theorem](https://www.sciencedirect.com/science/article/pii/S0196677400911192).

A nowhere-zero ternary flow on $L$ extends with constant current along each of those trails and around each reserved closed trail. It now conserves at every contracted site. On uncontracting, the two original owners have opposite net currents modulo three, and a unique value on their matching edge cancels these currents. All zeros in $G$ lie in $M\setminus S$. If $S$ is empty, an Euler orientation after contracting $M$ supplies the lift directly. This argument asks only for modular conservation at marked sites once their pair is identified. It gives no single-tour conclusion.

Every four-edge-connected graph has odd edge connectivity at least five, so Li, Luo and Wang's small-order theorem gives a three-flow on $L$ for $2k\le13$. This proves the six-marked-edge guarantee for every fixed matching. For at most $34$ prescribed physical edges choose $M$ with at most six hits, by the same matching-polytope argument as above. [Li, Luo and Wang, Lemma 2.14](https://arxiv.org/pdf/1707.06745).

More generally, if a physical set $F$ cannot be covered by a ternary circulation with all zeros in some perfect matching, choose $M$ meeting it in at most $\lfloor |F|/5\rfloor$ edges. **Every** four-edge-connectivity-preserving complete splitting at the contracted unmarked sites produces a four-edge-connected quintic graph without a three-flow, of order at most $2\lfloor |F|/5\rfloor$. In particular the smallest size of an uncoverable prescription, if one exists, equals the number of edges in the smallest four-edge-connected quintic counterexample. The inequality in one direction follows from compression and quintic degree. In the other direction take all the edges of a smallest counterexample. The same equality holds if arbitrary circulations are allowed. This ties the obstruction size to graph order and leaves its absolute boundedness open.
