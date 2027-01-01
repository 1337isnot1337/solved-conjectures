# Tutte's 5-flow conjecture: prescribed short-cycle half-flow pairs

**Scope.** Restricted theorem and exact criterion for Rajník’s stronger half-flow-pair approach to Tutte’s 5-flow conjecture. The original written self-audit predates the [partial Lean formalization](FORMALIZATION.md) of the pentagon criterion. This approach gives a sufficient condition for a 5-flow. Necessity and the unrestricted conjecture do not follow. No independent mathematical review or priority claim.

## Definitions and results

On a graph with an arbitrary reference orientation, an integer $`k`$-flow is a conserved edge assignment with absolute values at most $`k-1`$, allowing zero. A half-flow pair is a 2-flow $`\alpha`$ and a 4-flow $`\beta`$ such that $`|\beta(e)|\ge2`$ whenever $`\alpha(e)=0`$. The known combination $`(5\alpha+\beta)/2`$ is a circular 5-flow: each nonzero $`\alpha(e)`$ gives absolute combined value at least $`(5-3)/2`$ and at most $`(5+3)/2`$, and otherwise the absolute value is 1 or $`3/2`$. Integrality of feasible circulations with integer lower and upper bounds then gives an integer nowhere-zero 5-flow in an orientation making the circular flow positive.

Let $`G`$ be a finite simple cubic graph with a specified 2-factor $`\mathcal F`$, and let $`M`$ be its complementary matching. Call the half-flow pair compatible if $`\alpha`$ has support exactly $`\mathcal F`$. Contract each factor cycle, retaining matching edges as a quotient multigraph, with their positions remembered on the factor cycles.

1. If $`\mathcal F`$ consists of pentagons, a compatible half-flow pair exists **if and only if the quotient multigraph is bipartite**. Loops count against bipartiteness. Thus the bipartite-quotient condition suffices for a nowhere-zero 5-flow, even with arbitrary positions of the matching ends.
2. For a factor consisting of pentagons and hexagons, there is an exact rule for compatible half-flow pairs. Orient each matching edge and put its magnitude in $`\{2,3\}`$. At a pentagon require two edges of magnitude 3 with the same sign and three edges of magnitude 2 with the opposite sign, where signs are the outward signs of incidences. At a hexagon require balance separately between positive and negative incidences for each magnitude. If any magnitude 3 appears, the three positive incidences must not be cyclically consecutive. A compatible pair exists exactly when such matching data exist. The two incidences of an internal matching chord have opposite signs, as usual.
3. On an arbitrary finite graph, a half-flow pair for which the displayed combination is already integer exists precisely when the graph admits a nowhere-zero 4-flow. In particular an integral output cannot generally be imposed on this construction when trying to prove the 5-flow conjecture.

## Exact boundary range for any fixed factor

The support of a 2-flow in a cubic graph is a union of cycles. The known argument of Gáborik–Kurz–Mazzuoccolo–Rajník–Rieg shows it must span in a half-flow pair: a vertex outside its support would have three magnitudes in $`\{2,3\}`$ for the 4-flow, and two such values cannot sum to the third. Conversely for a fixed factor it suffices to build a 4-flow heavy on every matching edge; give each factor cycle a directed unit 2-flow.

Orient each factor cycle cyclically and let the matching-edge outward incidences in that cyclic order be $`b_1,\ldots,b_k\in\{2,-2,3,-3\}`$. If $`y_i`$ is the flow on the cycle edge directed from vertex $`i`$ to $`i+1`$, conservation is $`y_i-y_{i-1}=-b_i`$. Thus the matching data extend to a 4-flow on this block precisely if the $`b_i`$ sum to zero and the prefix sums (including zero and the full sum) have range at most six. Indeed the $`y_i`$ are these prefix sums negated and translated by an integer; a translate lies in $`[-3,3]`$ exactly under the range condition. Matching data agree across blocks by construction, so this local test is jointly necessary and sufficient. It works for chords and parallel edges in the quotient as well.

## Evaluating the local test on pentagons and hexagons

Let $`s_2,s_3`$ be the positive-minus-negative counts for the respective magnitudes. Conservation means $`2s_2+3s_3=0`$; hence $`s_2=3t`$, $`s_3=-2t`$ for an integer $`t`$. For odd length 5, parity gives $`t`$ odd, and $`|s_2|+|s_3|=5|t|\le5`$ gives $`t=\pm1`$. Equality leaves exactly the two same-sign 3s and three opposite-sign 2s. The sum of the positive increments is six, so the prefix range cannot exceed six in any cyclic order.

For length 6, the parity instead gives $`t`$ even, and $`5|t|\le6`$ implies $`t=0`$. Thus the signs balance within each magnitude, and there are three positive and three negative incidences. If all magnitudes are two the range is at most six. Otherwise the sum $`P`$ of the three positive increments is 7, 8 or 9. The prefix range equals the maximum sum of a cyclic interval (use the zero total to take the complementary interval when necessary). If the three positive positions are cyclically consecutive, the range is $`P>6`$. If not, an interval with at most two positives has sum at most six. An interval with all three positives must contain a negative. For $`P\le8`$ that negative reduces the sum to at most six; for $`P=9`$ all magnitudes are three, so again it reduces the sum to at most six. This proves the exact rule.

## Passing from local to global on a pentagon factor

At each pentagon the signs are fixed by whether its magnitude-3 edges point out or in. An edge of either magnitude must go between opposite types, because the two terminal signs on one edge are opposite. This gives a bipartition of the quotient, and excludes its loops. Conversely, a 5-regular bipartite multigraph decomposes into five perfect matchings by Hall's theorem and iteration. Take two of the matchings as magnitude 3, orienting from the first part to the second. Give the other three magnitude 2, orienting from the second part to the first. The local condition holds independently of port order and produces the 4-flow by the prefix construction. With the unit flow on the factor, this gives the stated half-flow pair.

## Even-cycle smoothing: a sufficient condition for unbounded cycle lengths

Let the fixed factor consist of pentagons and even cycles of arbitrary lengths. At each even cycle, pair its matching ports in consecutive pairs in cyclic order. (There are the two alternating pairings.) Regard each pair as a continuation between its two matching edges. The continuation system partitions the matching edges into strands with endpoints at pentagons, and closed strands with no endpoint. Suppress the even-cycle continuations and retain the pentagon endpoints, giving a 5-regular multigraph $`Q`$ on the pentagons. A strand with both ends in one pentagon gives a loop in $`Q`$.

If the pairings can be chosen so that $`Q`$ is bipartite, a compatible half-flow pair exists. Use the preceding oriented 2/3 assignment on the strand edges of $`Q`$, and propagate each assignment with the consistent orientation along its whole strand. For closed strands choose a directed circulation of magnitude two. At each even block, the two incidences of every paired port have the same magnitude with opposite signs. Hence their sum is zero; reading from a gap between consecutive pairs shows every even-length prefix is zero and each other prefix lies in $`[-3,3]`$. This gives a range of at most six regardless of how many strands pass through a block or how long the block is. At the pentagons the exact local pattern has already been verified. Apply the prefix criterion to extend the matching data. If there are no pentagons, the quotient condition is vacuous and this construction simply orients the closed strands.

Conversely, among compatible witnesses whose matching data cancel in consecutive pairs at each even block, suppression necessarily gives a bipartite strand quotient: each strand carries a single magnitude and the two terminal incidence signs are opposite, so the pentagon type argument applies. This conditional converse is not claimed for all compatible half-flow pairs.

## Balanced segments on factor cycles of arbitrary lengths

There is a complementary construction in which even the odd cycles of the prescribed 2-factor can be arbitrarily long. Partition each cyclically ordered factor cycle into successive segments of lengths 2 or 5. At the 2-segments pair and smooth the two matching incidences as above. Regard each 5-segment as a virtual pentagon block with five ports $`1,\ldots,5`$ in linear order. The matching strands between virtual blocks give a 5-regular multigraph $`Q`$, with closed strands omitted.

Suppose $`Q`$ is bipartite. At each virtual block form two slots, the first containing ports $`1,2`$, the second containing ports $`4,5`$; port 3 is in neither. Form a slot graph by retaining only strands whose two ends lie in slots, and join the two corresponding slots for each retained strand. If this graph has a perfect matching, the original graph has a compatible half-flow pair. The criterion is a low-degree matching test once the partition is specified: each slot has degree at most two, so each of its components is a path or an even cycle (parallel edges are allowed); a perfect matching exists exactly when every path component has even order. Equivalently it is a Hall test on the natural slot bipartition.

For a proof, give the selected strands magnitude 3, directed from the first quotient part to the second, and give the other strands magnitude 2 in the opposite direction. Assign each omitted closed strand a consistently oriented magnitude-two flow. Exactly one of ports $`1,2`$ and exactly one of ports $`4,5`$ then have magnitude 3. The four possible positive-3 positions, with increments $`+3`$ on them and $`-2`$ elsewhere, yield the prefix sequences

- Ports 1, 4: `0, 3, 1, −1, 2, 0`.
- Ports 1, 5: `0, 3, 1, −1, −3, 0`.
- Ports 2, 4: `0, −2, 1, −1, 2, 0`.
- Ports 2, 5: `0, −2, 1, −1, −3, 0`.

At opposite-type blocks the signs reverse, so all prefixes are still in $`[-3,3]`$. At a paired 2-segment they also remain in $`[-3,3]`$ and reset to zero. Hence all factor-cycle prefixes, concatenating every segment from a boundary, stay in the same fixed range. The preceding extension supplies the 4-flow.

The slot condition is also necessary among witnesses of this prescribed reset type: in a 5-segment with total zero and all prefixes in $`[-3,3]`$, the pentagon calculation forces two magnitude-3 ports with the same sign; checking the two positions gives exactly the four rows above or their negatives. Opposite types at both ends of every strand imply quotient bipartiteness. The magnitude-3 strands give the slot matching. This conditional equivalence does not assert that an arbitrary half-flow pair has zero resets at the prescribed boundaries.

## The parity obstruction

If $`(5\alpha+\beta)/2`$ is integral, then $`\alpha`$ and $`\beta`$ have equal edgewise parities. When $`\alpha=0`$, the pair condition makes $`\beta\ne0`$. When $`\alpha\ne0`$, $`\beta`$ is odd and thus also nonzero. So $`\beta`$ itself is a nowhere-zero 4-flow.

Conversely, for any nowhere-zero integer 4-flow $`\beta`$, the set of its odd-valued edges is Eulerian by conservation modulo two. Orient its circuits and give them unit magnitude to obtain $`\alpha`$; it agrees with $`\beta`$ modulo two. Outside this set, $`\beta`$ is even and nonzero, necessarily of magnitude two. Thus the half-pair condition holds and the combination is integral. This is an exact obstruction to forbidding half-integral values at the pair stage, not an obstruction to later rounding a circular 5-flow by the standard circulation theorem.

Two independent refinements are in [the sharp prescribed-pentagon threshold](PENTAGON-PAIR-THRESHOLD.md) and [the simultaneous odd-cycle routing theorem](ODD-FACTOR-ROUTING.md).

## Attribution and status

- [Tutte, A contribution to the theory of chromatic polynomials (1954)](https://doi.org/10.4153/CJM-1954-010-9), standard source for the 5-flow conjecture; [Seymour, Nowhere-zero 6-flows](https://doi.org/10.1016/0095-8956(81)90058-7) provides the classical universal 6-flow theorem.
- [Gáborik, Kurz, Mazzuoccolo, Rajník and Rieg, Manhattan and Chebyshev flows](https://arxiv.org/html/2510.22234), Definition 21, Proposition 22, Lemma 23 and Corollary 24 give the flow-pair definition, implication, and perfect-matching reformulation. Conjecture 26 is the general half-flow-pair conjecture. [Rajník's workshop statement](https://arxiv.org/html/2511.02892#S6) gives the same implication and reports finite verification.
- [Ulyanov, Graph Puzzles V.1-preview, December 2026](https://hexagonmath.org/pdf/2612.00959v1) studies distinct circular flow-number constructions and retains Tutte's unrestricted conjecture.
- Searches for pentagon factors, bipartite quotients and half-flow pairs did not locate this precise prescribed-factor equivalence, hexagon boundary characterization, or the integrality obstruction in the checked sources. This is not a novelty or priority guarantee.
