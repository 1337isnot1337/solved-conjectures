# Asymmetric double-slot grids for overfull BEC pieces

**Scope:** Exact BEC packing for two variable-sized overfull piece partitions, with unequal degree caps. Compared with the [balanced double grid](ORIENTED-DOUBLE-SLOTS.md), the two colors of double cells now have different row and column sequences, realized by two edge-disjoint bipartite flows. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## Setting

Let A=a+1 and B=b+1 grow, and n=AB−1. The source consists of P parts of sizes A+s_i; the target consists of Q parts of sizes B+t_j. All surpluses are positive, their minima are at least two, and within each input they are comparable to their respective mean surpluses s̄ and t̄ with fixed comparison constants. Suppose max s_i=o(A), max t_j=o(B), and the maximum exterior degree in each input is at most a sufficiently small fixed multiple of its own mean surplus (δs̄ for H and δt̄ for F). The internal graphs are arbitrary subject to the original caps a,b. Then the two graphs pack. Neither the degree caps nor the piece orders need coincide.

## Two surplus sequences

Put z_A=A−Q and z_B=B−P. These are positive since the parts are overfull, and z_A=o(A), z_B=o(B), with P∼B and Q∼A. Start with a complete P-by-Q grid of single cells. Its row i needs s_i+z_A doubles and its column j needs t_j+z_B doubles to reach the actual sizes. The complement of a source part has minimum degree at least s_i; that of a target part, at least t_j. By the elementary matching argument in the balanced proof, each has that many disjoint complement pairs available.

Use exactly s_i source-oriented doubles in row i, and exactly z_A target-oriented doubles in row i. For target-orientation column counts f_j choose integers by proportional rounding of λt_j where

~~~math
\lambda=\frac{P z_A}{\sum_j t_j}
=\frac{P z_A}{B z_A-1}\le1.
~~~

The inequality uses (B−P)z_A≥1. Round up or down to achieve total Pz_A. As λ tends to one and t_j≥2, we have f_j comparable to t_j and f_j≤t_j. This gives feasible pair supplies for the target orientation. The source-oriented column demand is h_j=t_j+z_B−f_j. Its sum is Σ_i s_i=A z_B−1. Because 1−λ=O(z_B/B), and t_j=O(Bz_A/A), we have h_j=O(z_B), uniformly: the surplus rounding loss is O(z_B z_A/A+1)=O(z_B).

## Realize the two double-cell graphs without overlap

Use the following elementary max-flow observation. In a complete bipartite grid with forbidden rectangle **entries** of maximum degrees P_X and P_Y on the two sides, let nonnegative integer row and column demands have common total R and maxima D_X,D_Y. A sufficient condition for a simple realization avoiding forbidden entries is

~~~math
R\ge D_X(P_Y+D_Y)+D_Y(P_X+D_X).
~~~

Indeed, for subsets of sizes x,y the available count is at least xy−min(P_X x,P_Y y). If y≥P_X+D_X this meets all demand on the selected rows, and if x≥P_Y+D_Y it meets all demand on the selected columns. In the remaining small-small case the required max-flow cut lower bound is at most D_X x+D_Y y−R≤0. The integral bipartite max-flow criterion proves the observation.

First realize the source orientation without any forbidden cells. Its maxima are D_X=O(Az_B/B) and D_Y=O(z_B), and its total is asymptotic to A z_B. Thus 2D_XD_Y=o(A z_B), and the condition holds. Now forbid these cells and realize the target orientation. Its maxima are z_A and O(Bz_A/A), and its total is asymptotic to B z_A. The first realization has degree bounds P_X=O(Az_B/B) and P_Y=O(z_B), so the sufficient right-hand side for the second is

~~~math
O(z_A z_B+B z_A^2/A)=o(B z_A).
~~~

Thus both orientations fit and are edge-disjoint. Double each of their cells, with its designated orientation. The resulting row and column position counts are exactly the part orders.

## Pack using the weighted injection local lemma

In each part select the required disjoint source- or target-oriented complement pairs, randomly permute the pair objects into their oriented double slots, and independently permute the remaining labels into the singleton positions. There can be no internal-to-internal conflict because any multiply occupied cell has a designated nonedge. As in the [balanced double-slot proof](ORIENTED-DOUBLE-SLOTS.md), give a label weight the reciprocal of its permutation pool size. Source pair pools have sizes s_i comparable to s̄; target pair pools have sizes f_j comparable to t̄. Singleton pools remain of orders A and B, respectively. For each vertex the weighted sum over its own-piece neighbors is at most three, two from the paired labels and one from the singleton labels. Each external-neighbor sum is O(δ) because its outside degree is bounded by δ times the mean surplus on that side. These bounds do not compare s̄ with t̄.

For each atomic conflicting edge placement the probability is at most four times the product of its four endpoint weights, with the falling factorial factor when two objects share a permutation. The possible opposite labels at each position have total weight one. Summing first over positions of a specified label cancels its own weight; summing over neighbors then yields one O(δ) exterior sum and one O(1) ordinary sum. Slots and pair objects use at most two positions/endpoints and only multiply this bound by constants. Thus the canonical injection local lemma has O(δ) neighboring probability mass for every bad event and applies for sufficiently small δ. Internal-internal pairs were excluded by the oriented grid itself.

## Example regimes and limits

The hypotheses can hold with genuinely distinct caps and nonuniform pieces. Choose A and B odd and comparable but with distinct limiting ratio, and take z_A and z_B of order √A and √B, respectively. Put P=B−z_B, Q=A−z_A and distribute the integer surplus sums A z_B−1 and B z_A−1 as evenly as possible on the two sides. The resulting part orders are valid and overfull; in each part take an (A−1)-regular graph on the source side or a (B−1)-regular graph on the target side. Such internal circulants exist because the caps are even and below part orders. If nonzero exterior links are desired, in pairs of same-size pieces remove a small even number of internal regular layers and add the same number of cross perfect matchings, respecting the corresponding mean-surplus cap. Both original degree caps can thus be attained exactly with unequal values.

The result does not treat arbitrary mixtures of underfull and overfull pieces, and the exterior cap is relative to the smaller matching-pool scale, not to the full degree cap. The flow step uses exact n=AB−1; this is the exact BEC boundary for unrestricted growing a,b, not a numerical finite-order verification. The argument credits the canonical-injection local lemma of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). It leaves unrestricted BEC open and makes no priority claim.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/9549672c9c66b6835d7908049b04ff4f8c0076f1/research/bec-asymmetric-double-slot-grids.md). See the [scope and verification audit](AUDIT.md#two-sided-grids-and-oriented-doubles).
