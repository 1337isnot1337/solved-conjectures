# Simultaneous reconnections of optimal partial five-flows

In a cubic graph take a vertex $`u`$ and its three distinct neighbors. View their three spokes as a tree with six labelled exterior ports, two at each neighbor. Call the three sibling pairs $`A,B,C`$. Keep $`A`$ fixed. There are two alternative ways to pair the four ports of $`B,C`$ across the two neighbors. Counts below are numbers of modular five-flows in fixed reference directions.

If the original graph has no nowhere-zero five-flow, **both alternative graphs have exactly $`(N_B+N_C)/2`$ nowhere-zero five-flows**, where $`N_B,N_C`$ count original flows whose only zero is the indicated spoke. Thus if the two alternative counts disagree, the original graph has a five-flow. On arbitrarily many disjoint trees, nonuniform counts after simultaneous changes force a strict improvement in the number of zeros on the original graph.

## The all-orders improvement test

Mark $`r`$ vertex-disjoint trees of this form. Designate the fixed pair $`A_i`$ at each. Any other fixed zero edges can be deleted in advance, away from the trees and their six port edges. They contribute the same number of zeros to all original assignments below. At each tree use the following three local conditions on its six boundary currents.

* $`P_i`$ retains its original pairing and requires all three spokes to be nonzero.
* $`D_i`$ retains the original pairing with exactly one of the spokes to $`B_i,C_i`$ zero and both other spokes nonzero.
* $`Q_i`$ uses either chosen cross-pairing and requires all three of the new spokes to be nonzero.

In each condition all six port currents are nonzero and sum to zero. The spoke currents are uniquely forced by the three pair sums. Write $`Z`$ for the physical flow count after contracting the indicated local conditions with the common exterior. Each $`D_i`$ is a sum of the counts of two actual edge deletions, as their nonzero requirements are disjoint.

Let $`N_{\lt r}`$ count original assignments nonzero away from these trees, with every fixed-pair spoke nonzero and fewer than $`r`$ further zeros. For **every** choice of the $`r`$ cross-pairings,
```math
 N_{\lt r}\ \ge\ \frac{|2^rZ(Q_1,\ldots,Q_r)-Z(D_1,\ldots,D_r)|}
                           {3(2^r-1)}\qquad (r\ge1).
```
In particular, suppose an optimum row has one of the designated two spokes zero at every marked tree and no other zeros apart from the fixed deletions. Every one of the $`2^r`$ simultaneous cross-pairings then has the **same positive count**
```math
 Z(Q_1,\ldots,Q_r)=2^{-r}Z(D_1,\ldots,D_r).
```
With no fixed deletions this is a nowhere-zero five-flow on each reconnected graph. The number of optimal original assignments with the specified choices of holes is divisible by $`2^r`$. A discrepancy in any one of these count tests certifies an original assignment with fewer holes.

For the proof, the single-tree inequality below applies after any mixture of the other conditions is inserted. Use linearity for a sum of private deletions. In the telescoping difference $`2^r Z(Q_1,\ldots,Q_r)-Z(D_1,\ldots,D_r)`$, the term changing the $`j`$th tree has absolute value at most
```math
 3\cdot2^{j-1} Z(Q_1,\ldots,Q_{j-1},P_j,D_{j+1},\ldots,D_r).
```
Every assignment counted here returns uniquely to the original trees by keeping all exterior currents. At a crossed tree the original $`A_i`$ sum is nonzero, so the other original pair sums cannot both vanish. Hence at most one zero is introduced there, and none is introduced at the retained $`P_j`$. The return is injective because all tree currents are forced by their port words. Each mixed count is at most $`N_{\lt r}`$. Sum the geometric series. The proof allows direct wires between different marked trees and arbitrary connections through the rest of the graph.

## The single-tree identity and its local information

For a six-port exterior let $`T(w)`$ count flows at nonzero outward port word $`w`$. Conservation requires the sum of the six entries to vanish. Simultaneous scaling gives 205 normalized words with first coordinate one. The tensor is a linear combination of the 41 columns indexed by set partitions of six labels without singleton blocks. A column is one when the current sum on each block vanishes and zero otherwise. Indeed inclusion-exclusion over zero internal edges gives unrestricted flow counts on the retained subgraphs. For each such subgraph conservation imposes the block sums on its terminal components, and every attainable demand has the same number of solutions. The calculation uses the physical partition method of Kochol. [Kochol, *About Counterexamples to the 5-Flow Conjecture*](https://doi.org/10.1016/j.endm.2005.06.004). [Six-port partition evaluations](BOTH-SHORES-OF-A-MINIMUM-CYCLIC-SIX-CUT-CONTAIN-ODD-CYCLES.md).

Take the original pairs in order as $`01,23,45`$. The full matrix of partition columns has rank 40. Its restriction to the 81 words that pass $`P`$ has rank 29. The resulting kernel has a basis with a direct interpretation. Ten basis elements are the partition columns containing at least one of $`01,23,45`$ as a two-element block. The eleventh is the signed sum of the eight pairings obtained from $`02,34,51`$ by independently swapping the two ends of each original sibling pair. Use the sign of the permutation. This last function is alternating in the two entries of each sibling pair. The verifier checks the ranks, independence and vanishing on all 81 words by exact integer elimination. Thus any physical tensor with $`Z(P)=0`$ has this form, since each word count is nonnegative.

Fix the four exact currents at $`A,C`$ with both pair sums nonzero, and place $`t,-t`$ on $`B`$. Among the ten basis elements only those containing the block $`B`$ can contribute. Each such element is independent of $`t`$. The alternating term cancels on replacing $`t`$ by $`-t`$ and adding. **Conditional on these four exact far currents in a private flow, the two magnitudes of the through current at the opposite endpoint of its zero edge have identical total count.** This holds for every nonempty conditioning event of this form.

For the exact reconnection identity at $`Z(P)=0`$, sum instead over interchanging the two entries of $`A`$. Neither the private condition nor the crossed condition sees this order. The alternating term again cancels. In the resulting sum all four choices of $`t`$ have equal weight. If $`C`$ carries $`x,y`$, the new two sums exclude precisely $`t=-x,y`$ for one cross-pairing or $`t=-y,x`$ for the other. The forbidden values are distinct because $`x+y`$ is nonzero. Therefore exactly half the $`B`$-private mass passes each alternative. Interchanging $`B,C`$ gives the other half-count, and any exterior word passing the alternative with the original $`A`$ intact must come from one of these two private conditions. This proves $`2Z(Q)=Z(D)`$.

For arbitrary $`Z(P)`$ the same partition columns give the quantitative inequality
```math
 |2Z(Q)-Z(D)|\le3Z(P).
```
Here is an exact certificate for $`Q=01,24,35`$. Group the 81 words passing $`P`$ under the eight port permutations preserving both pairings, with normalization by simultaneous scaling after each permutation. Use lexicographically least representatives and sort the 18 orbits in increasing order. Multiply each orbit's total count by the corresponding integer
```math
 (3,12,12,-3,12,12,-12,12,9,-12,9,12,3,12,12,-3,12,12).
```
Their sum is $`4(2Z(Q)-Z(D))`$. The verifier checks the identity on every partition column. Every coefficient has absolute value at most twelve, giving the inequality. Relabeling gives the other alternative. Restoring the factor four for all scalar multiples multiplies all terms by the same factor. [Exact certificate and coupled two-tree check](verify_private_claw_reconnections.py).

## Pairings possible at a smallest counterexample

In a smallest counterexample every spoke has a private flow, so any two failed pairings on the same six ports must be edge-disjoint as perfect matchings of the six labels. Indeed keeping one common sibling pair and crossing the other two has strictly positive count by the identity just proved, applied with either failed tree as baseline. Every reconnected cubic graph is bridgeless and of the same order. To see this, the exterior of the original claw is connected. Otherwise each component uses at least three ports by ordinary three-edge-connectivity, so there are two components using three each. If one of them were cyclic, then it and its complement would both be cyclic: the complement contains the claw tree joined to the other component by three edges. Cyclic six-edge-connectivity excludes this. A cubic tree bank of width three is a singleton, which would put the entire graph on six vertices, contrary to its girth. In the connected exterior both banks of every new tree edge meet ports. An old exterior edge remains on a cycle since contracting the old tree and expanding the new connected tree preserves the alternative connection between its ends. Thus each failed alternative is itself a smallest counterexample and has the same private-edge property. [Kochol's cyclic connectivity theorem](https://www.sciencedirect.com/science/article/pii/S0095895603000807).

Consequently at most five of the fifteen pairings can fail. **Four failures force the fifth.** Four disjoint matchings have a unique fifth completing a one-factorization of $`K_6`$. The partition matrix on the union of words passing at least one of the four has rank 39. Its kernel in the physical span is the line of the previously calculated one-factorization tensor, which vanishes on precisely the five corresponding tree closures. The verifier checks rank 39 for all 30 choices of four factors and checks the spanning tensor directly. [The one-factorization tensor](BOTH-SHORES-OF-A-MINIMUM-CYCLIC-SIX-CUT-CONTAIN-ODD-CYCLES.md).

Choose among the minimum-order counterexamples one of least girth $`g`$, and take the center on a $`g`$-cycle. The two exterior ports by which this cycle leaves the claw belong to different original sibling pairs. Its remaining path in the exterior avoids the third neighbor of the center, whose presence on a shortest cycle would make its edge to the center a chord. Any new pairing joining the two indicated exterior ports shortens this cycle by two. The resulting graph is bridgeless of the same order and has girth below $`g`$, so it has a five-flow by the choice of graph. A full one-factorization uses that pair once. There can therefore be at most three failed pairings here, and **at least twelve of the fifteen cubic arrangements have a five-flow**. Whether the simultaneous count identities force an improvement on the original graph at every minimum remains open.
