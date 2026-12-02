# Common long-axis projections must be points

**Erdős #217, issue #1188. Partial obstruction.** In the balanced four-cloud matching model, if the four long pairs have a common limiting direction (up to sign), every cloud has a one-point projection in that direction at any common tight short scale. This removes the binary and near-balance restrictions on the projected atomic weights. It does not use medium degree caps.

## Why a nontrivial support would line up across all four clouds

Use the notation of [uncapped high cross spectra](uncapped-high-cross-spectra.md). The four clouds have $`m+o(m)`$ vertices with $`n=4m`$. Let $`L,R`$ be the two coarse sides, each comprising two clouds, so the four long pairs are the edges of $`K_{2,2}`$, split into two matchings with disjoint exact length palettes after removing $`o(m^2)`$ edges. Orient the limiting long axes along a common unit vector $`e`$; this choice is about the sign of the projection coordinate and need not agree with the direction of every ordered displacement. Use the same convergent marginal law for each cloud's normalized projection onto $`e`$.

The total high mass in the long pairs is at least $`2m^2-o(m^2)`$, since there are $`4m^2+o(m^2)`$ long edges and only $`2m^2+O(m)`$ low edges in the whole crescent. Take limits along a subsequence. Positive high mass is a property of the matching, by the defect estimate. If only one long matching has positive high mass, it must contain $`2m^2-o(m^2)`$ high edges. Its two pairs therefore have high fraction one. The high-edge support lemma gives point projections at all four clouds in this case.

Otherwise the four pairs have positive high mass. In each pair the high-edge support lemma forces the two projected supports to be finite exact translates, with high edges supported on equally indexed atoms in increasing order. This alignment is unchanged if the first-order centered difference for a pair uses the opposite axis orientation. Since $`K_{2,2}`$ is connected, all supports have the same cardinality and ordered list of gaps. For a contradiction, suppose the cardinality is at least two.

## A split applied to every support

Split the ordered atoms at the same internal index in all four clouds. Select a common orientation and cut so that the sum $`T`$ of the four upper-packet masses is at most two: if necessary reverse the axis and take the complementary split. Write $`u_i\in(0,1)`$ for the upper mass of cloud $`i`$, and put $`T_L=\sum_{i\in L}u_i,\ T_R=\sum_{i\in R}u_i,\ T=T_L+T_R`$. For a long pair $`ij`$, call an edge crossing if it joins the lower packet on one end to the upper packet on the other. The total crossing mass over all four pairs, in units of $`m^2`$, is
```math
O=\sum_{i\in L,\ j\in R} \bigl(u_i(1-u_j)+(1-u_i)u_j\bigr)
=2T-2T_LT_R
\ \ge\ 2T-\tfrac12 T^2 .
```

In constructing the finite packets, discard $`o(m)`$ points by localizing around the limiting projected atoms and imposing slowly growing normalized spatial bounds. The normalized distance remainder still tends to zero there. Relative to the common alignment offset for each pair, the first-order distance on crossing packets has opposite strict signs for the two crossing orientations, with a fixed positive gap from zero. Consequently an exact length cannot occur on both orientations within the same pair. Also all but $`o(m^2)`$ crossing edges have low rank: their first-order limits are outside the support of the high-edge law. Both claims follow by using disjoint closed windows for the two signs, separated from the alignment offset. They do not require the first-order offsets or the windows of different pairs to coincide.

## Rank capacity

For one pair $`ij`$ define
```math
c_{ij}=\max\{\min(u_i,1-u_j),\ \min(1-u_i,u_j)\}.
```
A low exact length can contribute at most $`c_{ij}m+o(m)`$ crossing edges in this pair, plus the number of its pinned isosceles triples there. In fact only one orientation is available, and $`d\le1+\binom d2`$ at every vertex of its smaller side. Since each retained length is in at most one long matching, its overall crossing capacity ignoring these errors is $`Cm`$, where $`C`$ is the maximum of the two matching sums of $`c_{ij}`$. The pinned triples over all retained low ranks are $`o(m^2)`$ by the [saturation identity](diagonal-band-saturation.md). At original rank $`j`$ there are also at most $`j`$ crossing edges. Therefore
```math
O\ \le\ \lim_{m\to\infty}\frac{1}{m^2}
              \sum_{j\le 2m}\min(j,Cm)
=\ 2C-\tfrac12 C^2.
```
The same bound holds with all the discarded edges restored in the total by the uniform $`o(m)`$ size errors and the $`o(m^2)`$ pinned and deletion budgets.

For each pair, $`c_{ij}\le\max(u_i,u_j)<u_i+u_j`$. Each matching covers all four clouds, so $`C<T\le2`$. The function $`2s-s^2/2`$ is strictly increasing on $`[0,2]`$. Its values at $`C,T`$ contradict the lower and upper bounds for $`O`$. This proves the claimed collapse.

The conclusion is longitudinal only. It does not yet exclude a vertical finite profile when the medium band uses high ranks, or establish the balanced matching template or a tight nontrivial scale for arbitrary crescents. The full [Erdős #217](https://www.erdosproblems.com/217) remains open.
