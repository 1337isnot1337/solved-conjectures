# A sharp transition for prescribed pentagon $`t`$-flow pairs

**Scope.** Exact threshold behavior in the stronger flow-pair framework related to Tutte's 5-flow conjecture. It concerns a *prescribed pentagon factor*, not all half-flow pairs on the graph and not ordinary nowhere-zero 5-flows. Direct written audit only; no independent mathematical review, formal verification, or priority claim.

## Statement

Let $`G`$ be a finite nonempty simple cubic graph with a fixed spanning pentagon 2-factor $`\mathcal F`$ and complementary matching $`M`$. Form the quotient multigraph $`Q`$ by contracting factor pentagons. For integers $`0<p<q`$, use the $`t=p/q`$ flow-pair definition of [Gáborik, Kurz, Mazzuoccolo, Rajník and Rieg](https://arxiv.org/html/2510.22234#S5): a 2-flow supported on $`\mathcal F`$ and an integer circulation of magnitudes at most $`p+q`$, of magnitude at least $`q`$ on all of $`M`$.

- No such prescribed pair exists for $`t<1/2`$.
- For $`1/2\le t<2/3`$, it exists exactly when $`Q`$ is bipartite. In fact a bipartite $`Q`$ works for every $`t\ge1/2`$ in the stated range $`t<1`$.
- The barrier $`2/3`$ for nonbipartite quotients is attained in infinitely many simple cubic graphs, even with simple nonbipartite quotients. At $`t=2/3`$ with $`p=2,q=3`$, one gets an exact local description of the allowed absolute matching values and their signs.

## Forced separation of the two sign classes

At a pentagon, write the outward matching incidences as signed integers. Their sum is zero by conservation. Since magnitudes are between $`q`$ and $`p+q<2q`$, one incidence cannot balance four, and there must be two of one sign and three of the other. Call them the two-side and three-side respectively, regardless of their actual signs. The sum of the magnitudes on the two-side is at least $`3q`$ and at most $`2(p+q)`$, forcing $`p/q\ge1/2`$.

Every magnitude on the two-side is at least $`3q-(p+q)=2q-p`$. Every magnitude on the three-side is at most $`2(p+q)-2q=2p`$. If $`p/q<2/3`$, these ranges are disjoint. Thus a matching edge must connect a two-side incidence to another two-side incidence or a three-side to a three-side. Its two actual signs are opposite. Number the pentagon types according to the sign of the two-side; then all edges of $`Q`$ join opposite types. In particular, a loop cannot occur.

## Bipartite quotient construction for all denominators

For bipartite $`Q`$, decompose the 5-regular bipartite multigraph into five perfect matchings by Hall's theorem and iteration. Give two matchings magnitudes $`\lfloor 3q/2\rfloor`$, $`\lceil 3q/2\rceil`$, oriented from the first part to the second. Give the other three magnitude $`q`$ in the opposite direction. Their outward sum is zero at each block. Each magnitude belongs to $`[q,p+q]`$ when $`p/q\ge1/2`$, including odd $`q`$. Around a factor cycle, the prefix sums of the signed matching incidences have range at most $`3q`$, the total of the positive increments. Since $`3q\le2(p+q)`$, the negative prefix sums can be translated by an integer into $`[-(p+q),p+q]`$, exactly extending the matching values to the original cycle edges. Add the unit flow on the factor to obtain the prescribed pair.

## The first possible nonbipartite cases

At $`p=2,q=3`$, the two-side values are at least 4 and at most 5, and the three-side values are between 3 and 4. Equality of the two totals leaves just
```math
\{4,5\}\text{ versus }\{3,3,3\}
\quad\text{or}\quad
\{5,5\}\text{ versus }\{4,3,3\}.
```
Call these types A and B, respectively. In either type the total of the positive increments is at most ten, so any cyclic port order extends to cycle-edge values in $`[-5,5]`$ by the prefix construction. Thus assigning edge magnitudes and orientations so that these local signatures hold is both necessary and sufficient for a prescribed pair. At magnitudes three and five each edge must join opposite two-side signs; at magnitude four it joins opposite signs for equal types A/A or B/B, and equal signs for unlike A/B. Each vertex has exactly one magnitude-four incidence.

For an explicit quotient use four vertices $`A_+,A_-,B_+,B_-`$, where the subscript is the two-side sign. Start with three magnitude-three and one magnitude-five edge between the $`A`$'s, and two magnitude-three and two magnitude-five edges between the $`B`$'s. Of the magnitude-three edges, replace one $`A_+A_-`$ and one $`B_+B_-`$ by $`A_+B_-`$ and $`B_+A_-`$. Add a magnitude-four edge from $`A_+`$ to $`B_+`$ and one from $`B_-`$ to $`A_-`$. Orient all magnitude-five edges from the plus vertex to the minus vertex, and all magnitude-three edges from minus to plus. Each block has precisely its type A or B signature. The quotient contains the triangle $`A_+A_-B_+`$, so is nonbipartite. Its pentagon expansion gives a simple cubic graph: distinct parallel quotient edges use distinct original endpoint ports, and there are no quotient loops.

If a simple quotient is desired, take $`L`$ copies of each quotient vertex for any $`L`$ greater than the maximum edge multiplicity. Replace each original edge between a given unordered pair by the matching defined by a cyclic shift of the copy indices. Use distinct shifts for the edges with those endpoints; on one edge of each pair in the exhibited triangle use shift zero. This is a simple 5-regular graph with the triangle on the zero-index copies, and each vertex keeps the same local signature. A connected component containing the triangle suffices. For arbitrarily large $`L`$ one may ensure connectivity by using shift zero on an edge along every adjacency of the original four-vertex graph, and shift one on another edge parallel to a zero-shift edge. The zero shifts connect the types at each index; the shift-one edge then connects successive indices. The graph remains simple and the signatures and arbitrary pentagon orders still extend. These examples attain exactly the threshold $`2/3`$ for their prescribed $`\mathcal F`$.

## Attribution

The $`t`$-flow-pair definition, the perfect-matching reformulation in cubic graphs, and the scalar flow consequence are established in [Manhattan and Chebyshev flows](https://arxiv.org/html/2510.22234), Definition 21 and Proposition 22, Lemma 23 and Corollary 24. The reference points $`t=1/2`$ and the general intermediate pair problem are posed there and in [Rajník's workshop note](https://arxiv.org/html/2511.02892#S6). The result here is the prescribed pentagon quotient equivalence, the $`2/3`$ separation boundary, and explicit unbounded sharp examples. The checked primary sources did not provide this exact statement; no priority claim.
