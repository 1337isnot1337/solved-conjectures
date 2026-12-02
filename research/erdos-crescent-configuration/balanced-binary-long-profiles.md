# The low-rank budget rules out balanced binary long projections

**Erdős #217, issue #1188. Partial obstruction.** In the balanced four-cloud matching model, suppose each cloud's projection along each incident long axis has exactly two limiting atoms, with both masses strictly between $`1/3`$ and $`2/3`$. This profile is impossible. No assumption on the medium degrees is needed. The short-scale limit itself need not be supported on two points; only the indicated projections do.

## Hypotheses and high-rank alignment

Use the balanced matching-band hypotheses, the common tight short scale, and the convergent axes of [the uncapped cross-spectrum note](uncapped-high-cross-spectra.md). There are four long pairs, split into two length-disjoint matchings, and each cloud has $`m+o(m)`$ points with $`n=4m`$. Keep the retained edges from that note. In addition to its high-rank degree estimate, the original saturation identity gives $`o(m^2)`$ pinned isosceles triples summed over all retained low ranks $`j\le n/2`$.

Choose $`0\le\varepsilon<1/6`$ so that every projected atom in the hypothesis has mass between $`1/2-\varepsilon`$ and $`1/2+\varepsilon`$. Work along a subsequence where the high fraction $`h`$ exists on each long pair. If $`h>0`$, the high-edge support lemma makes the two projected supports exact translates. The retained high edges asymptotically lie on the aligned pairs of projected atoms, low-to-low and high-to-high, up to $`o(m^2)`$ exceptions. Indeed the limiting high-edge measure is supported there, and one can choose the neighborhoods of the atoms shrinking sufficiently slowly to retain all but $`o(m^2)`$ edges. The aligned product mass is $`pq+(1-p)(1-q)\le 1/2+2\varepsilon^2`$, where $`p,q`$ are the respective lower-atom masses. So $`h\le 1/2+2\varepsilon^2`$ for every long pair, also when $`h=0`$.

The long pairs carry $`4m^2+o(m^2)`$ edges, whereas all the low ranks combined carry just $`2m^2+O(m)`$. Their high fractions therefore sum to at least two. No one of the four fractions can be zero: the other three would sum to at most $`3(1/2+2\varepsilon^2)<2`$. All four axes' projected atoms are thus aligned in their respective pairs.

## Off-diagonal edges and low ranks

In each long pair, call the low-to-high and high-to-low packet products **off-diagonal**. Each has its own first-order centered distance, differing from the other by twice the positive atom gap. In particular, after deleting $`o(m^2)`$ further edges, each exact length can meet at most one off-diagonal packet product in a given pair. To justify this, on any fixed bounded normalized coordinates the first-order distance error tends uniformly to zero; tightness permits slowly growing bounds while keeping that error small and discarding only $`o(m)`$ vertices per pair. Then restrict to narrow fixed disjoint windows about the two first-order offsets, or take the windows to zero slowly. At most $`o(m^2)`$ off-diagonal edges have high ranks by the high-edge support lemma.

The off-diagonal mass on each pair is at least $`(1/2-2\varepsilon^2)m^2-o(m^2)`$. Thus low ranks have at least $`(2-8\varepsilon^2)m^2-o(m^2)`$ off-diagonal edges in total. Outside those products, including removed edges, their remaining budget is at most $`8\varepsilon^2m^2+o(m^2)`$.

At low rank $`j`$ let $`O_j`$ count the retained off-diagonal edges and $`I_j`$ be the retained isosceles count. In a bipartite packet product with vertex set sizes $`a,b`$, a graph of one length has at most $`\min(a,b)`$ edges plus its number of pinned isosceles triples: on the smaller side, $`d\le1+\binom d2`$ at each vertex. An exact length is in only one of the two long matchings, and it meets at most one off-diagonal packet product in each of that matching's two pairs. Both products have smaller side at most $`(1/2+\varepsilon)m+o(m)`$. Hence
```math
O_j\le (1+2\varepsilon)m+o(m)+I_j.
```
The errors are uniform over $`j`$. This uses the original multiplicity $`j`$ throughout, even if some edges were removed. In particular $`j-O_j`$ is nonnegative. With $`\sum_{j\le n/2}I_j=o(m^2)`$, summing the excess gives
```math
\sum_{j\le n/2}(j-O_j)
\ge \sum_{j\le 2m}(j-(1+2\varepsilon)m)_+-o(m^2)
=\tfrac12(1-2\varepsilon)^2m^2-o(m^2).
```
But $`8\varepsilon^2<\tfrac12(1-2\varepsilon)^2`$ for $`\varepsilon<1/6`$, contradicting the remaining budget.

In the equal-mass case this is especially simple: nearly every low edge is off-diagonal, but low ranks above $`m`$ need a total of $`m^2/2+o(m^2)`$ edges outside those packets.

## A majority projection atom is unavoidable

More generally, at least one of the eight cloud-endpoint projections along a long axis has an atom of mass *strictly greater than one half*. Otherwise any long pair of positive high fraction has aligned product mass $`\sum_i p_iq_i\le1/2`$ by the bound $`q_i\le1/2`$, and a pair of zero high fraction satisfies the same upper bound on its high fraction. The total of the four high fractions is at least two, so all are exactly one half. Equality in the weighted average $`\sum_i p_iq_i\le1/2`$ forces every aligned $`q_i=1/2`$, because all $`p_i`$ on the common translated support are positive. There are then exactly two atoms, and the other endpoint has equal masses too. The equal-mass contradiction above applies to all four pairs.

This still does not rule out all profiles with heavier projected atoms, profiles flat on a long direction, or the unrestricted [Erdős #217](https://www.erdosproblems.com/217).
