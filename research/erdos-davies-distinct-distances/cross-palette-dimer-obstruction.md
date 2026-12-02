# Two-scale obstruction to nearly saturated cross palettes

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [near-saturated block analysis](near-saturated-cross-blocks.md) split separated almost-complete blocks into a diffuse-diameter-collapse case and a balanced transverse-dimer case. The second case is impossible, even when the two original cells have incomparable diameters.

## 1. Two receiver directions below the three-halves threshold

Let $`A,B_1,B_2`$ have equal size $`k\ge2`$, diameters $`r,s_1,s_2`$, and distinct exact lengths in each cross row and column. The two receiver centroids are at distances $`L_j`$ from the source centroid. Let $`\kappa`$ be the absolute determinant of the two receiver directions. Suppose $`r\le\kappa\min L_j/8`$, and let the two exact cross palette ratios be at most $`1+\epsilon_j`$ with $`0\le\epsilon_j<1/2`$. Then
```math
 1\le\frac8\kappa\sum_{j=1}^2
              \frac{\epsilon_j s_j}{(1-2\epsilon_j)L_j}.
 \tag{1}
```
To see this, let $`D_j`$ be the range, not the cardinality, of the squared cross palette. If each row and column misses at most $`\epsilon_j k`$ labels, the pinned squared means oscillate by at most $`\epsilon_j D_j`$. The squared-distance decomposition into a source-only term, a receiver-only term and $`-2u\cdot v`$ gives
```math
 D_j\le2\epsilon_j D_j+4rs_j.
```
In the notation of the [two-receiver inverse](transverse-receiver-packing.md), the normalized squared source radius therefore oscillates by at most $`2\epsilon_j rs_j/((1-2\epsilon_j)L_j)`$. That inverse bounds $`|p-p'|`$ by $`4/\kappa`$ times the sum of the two oscillations, after absorbing its common quadratic error. Apply it to a source diameter pair and divide by $`r>0`$. This proves (1), including for fixed slack bounded away from $`1/2`$.

## 2. An internally transverse dimer pair is impossible

Suppose $`A,B`$ each have $`m\to\infty`$ points, all cross rows and columns have distinct lengths, and $`\Delta(A,B)=(1+o(1))m`$. Write $`r,s`$ for their diameters and let the centroid separation $`L`$ satisfy $`(r+s)/L\to0`$. Use longitudinal direction $`e`$ between the centroids and transverse direction $`f`$.

**Conclusion.** The mean absolute transverse offset relative to its own diameter tends to zero in each of $`A`$ and $`B`$. In particular both empirical clouds, centered at their own centroid and scaled by their own diameter, converge weakly to the point mass at the origin.

Suppose instead that at least one of the two normalized transverse means stays positive on a subsequence. The [earlier dimer theorem](near-saturated-cross-blocks.md) then says both cells have two lobes of size $`m/2+o(m)`$ each, at transverse coordinates $`\pm(1/2+o(1))r`$ in $`A`$ and $`\pm(1/2+o(1))s`$ in $`B`$, measured relative to their own centroid. All longitudinal offsets inside $`A`$ are $`o(r)`$, and those in $`B`$ are $`o(s)`$; in particular each lobe has diameter $`o(r)`$ or $`o(s)`$, respectively.

Use the exact squared-distance formula $`d^2=\alpha_p+\beta_q-L^2-2u\cdot v`$ with $`u=p-a`$ and $`v=q-b`$. The total oscillation of $`\alpha_p+\beta_q`$ is $`o(rs)`$, by the pinned means and $`D\le8rs`$. The term $`-2u\cdot v`$ is $`-rs/2+o(rs)`$ on the two same-sign pairs of lobes and $`rs/2+o(rs)`$ on the two opposite-sign pairs. Thus there are two disjoint numerical bands. Each contains at least $`m/2+o(m)`$ exact labels by looking at a single pinned row into one lobe. Since together they use at most $`m+o(m)`$, each band contains at most $`m/2+o(m)`$ labels. Every one of the four individual lobe pairs is consequently nearly saturated, even after trimming each lobe to the minimum of the four lobe populations. Trimming does not increase any palette size, and that common population is still $`m/2+o(m)`$.

Swap the two original cells if needed to arrange $`r\le s`$. Take the positive lobe of $`A`$ as source and the two lobes of $`B`$ as its two receivers, after trimming. Denote their diameters by $`r'=o(r)`$, $`s_j'=o(s)`$. The centroid separation to either receiver is $`L(1+o(1))`$; the absolute determinant of their directions is $`(1+o(1))s/L`$. Indeed the receiver centroid displacement is $`s f+o(s)`$, and each vector from source to receiver is $`L e+o(L)`$; take their cross product. This argument is uniform under the trimming because every lobe has the stated uniform coordinate control. Now $`r'/s=o(1)`$ since $`r\le s`$. Thus the inversion hypothesis of (1) holds. Each slack $`\epsilon_j'`$ tends to zero and each $`s_j'/s`$ tends to zero, so the right side of (1) is $`o(1)`$, a contradiction.

This eliminates the dimer alternative without assuming a fixed positive angle between its two receiver directions. Their angle shrinks like $`s/L`$, but their diameters have shrunk faster than $`s`$. The remaining case, in which a tiny fraction of points can govern the original diameters, is not excluded.

## 3. No dense network of sub-three-halves cross blocks on a circle

Consider $`t\to\infty`$ disjoint cells, each of the same size $`m\ge2`$, with maximum cell diameter tending to zero. Suppose the empirical law of the unweighted cell centroids converges weakly to uniform measure on a fixed circle of positive radius, and all original cross rows and columns have distinct lengths. Fix $`\eta>0`$. Then only $`o(t^2)`$ ordered cell pairs can have a full cross palette at most $`(3/2-\eta)m`$.

For $`0<\eta\le1/2`$, suppose instead that the sub-three-halves cross graph has edge density bounded below on a subsequence. Pick a small fixed $`\tau>0`$; uniformly in the source centroid, the fraction of receiver centroids within $`\tau`$ is small for sufficiently small $`\tau`$. Indeed against the circle limit, shrinking balls have uniformly vanishing mass. This follows also for centers moving or escaping by taking subsequences; compact support of the limit guarantees tightness. Discarding such near pairs still leaves a dense graph. Some source thus has a fixed positive fraction of all cells as receivers at separation at least $`\tau`$. No small fixed projective cone around a direction from this source can contain all those receivers, or even a fixed positive fraction independent of cone width as that width tends to zero: a contradictory sequence of cones of vanishing angle would limit to a line on every fixed compact set, and the circle gives every line zero mass. If the source escapes, the statement need not hold, but the source can be selected in a fixed compact set after deleting the $`o(t)`$ centroids outside a fixed neighborhood of the limiting circle. Therefore this source has two receiver directions with determinant bounded below by some fixed $`\kappa>0`$. Their diameters and the source diameter tend to zero, and the factors $`\epsilon_j/(1-2\epsilon_j)`$ are bounded in terms of $`\eta`$. This contradicts (1). If $`\eta>1/2`$ the cross count is already at least $`m`$, so the assertion is immediate.

The key missing step for the original conjecture is not eliminated: [coarse synchronized palettes](coarse-structure-shared-palettes.md) are only partial palettes, and even full palettes of size $`O(m)`$ need not fall below the three-halves threshold. No implication from the global near-floor palette to sufficiently many such full cross blocks is proved here.
