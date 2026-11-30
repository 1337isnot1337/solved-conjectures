# Finite near-floor limits are impossible

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). It applies to the near-floor regime, not the full conjecture.

**Theorem.** Suppose isosceles-free planar sets A have n tending to infinity and Δ(A)/n tending to 1. After normalization to diameter 1 and centroid 0, they converge in Hausdorff distance to the circle of radius 1/2, and their empirical measures converge to its uniform arclength law.

The [prior limit classification](near-floor-limits.md) leaves a uniform circle or the equally weighted vertices of a regular k-gon, with k=2 allowed. We exclude every finite k. Work along a subsequence with fixed limiting vertices and clusters A_i, each of size m+o(n), m=n/k. Write c_i for their centroids and h for their maximum diameter; h tends to zero. The prior palette band argument gives m+o(n) distinct internal lengths in the union of the palettes of all clusters. It also gives d m+o(n) lengths in a band of a polygon chord with d partner clusters at each vertex. Each pin realizes the corresponding number of distinct incident lengths, to within o(n).

## Palette comparisons used below

If a union of labels has L+o(n) elements and every pin under comparison sees L+o(n) labels, its lists differ by o(n) labels, uniformly; this applies whenever L is a fixed positive multiple of n. It also shows that empirical probability laws of these lists differ by o(1) in total variation. If all labels under comparison lie in an interval of width W, their normalized means differ by o(W), by subtracting one endpoint of the interval. The comparisons also apply to squared distances or an affine rescaling of them. When comparing two pins to the very same target cluster B, their lists have equal sizes, and the difference of means is exactly |p−c_B|²−|p'−c_B|² by the centroid identity. If both balls have diameter at most u, expansion around the source centroid c gives
~~~text
|p−c_B|²−|p'−c_B|² = 2(c−c_B)·(p−p') + O(u²).
~~~
For distinct cluster pairs, baselines can be different: the comparison of means for a fixed pair only uses the width of that pair's intervals.

We will use two consequences. First, when two saturated bands each give every pin exactly one partner cluster, all cluster sizes are equal up to o(n), and the limiting two directions at each cluster are nonparallel, a contradiction follows at the maximum diameter u of the clusters in question, assuming u→0. Each cross-pair list stays within O(u) of the pair's own centroid baseline, so both projections of every intra-cluster difference are o(u) by the preceding identity. Choose a cluster realizing u. Second, the internal pinned distance laws of the original k clusters are asymptotically identical even after division by h (or h² for squared distances). This is the label comparison applied to the union of all internal palettes, including the self distance if needed. In particular, if any one of the centered and h-scaled clusters has a two-point Hausdorff limit of positive diameter with equal masses, every other cluster having a singleton or two-point limit must have a two-point limit of the same diameter. Indeed their empirical pinned laws must agree; for the split cluster the law has mass 1/2 at that positive diameter.

## Polygons with at least three vertices

Use the nearest-neighbor band of the regular polygon. It contains the lengths between adjacent clusters in cyclic order, and its palette has size 2m+o(n). For each edge i of this cycle let the squared baseline be b_i=|c_i−c_(i+1)|². All cross squared distances on that edge are within O(h) of b_i. Pass to a subsequence on which, for each pair of edges, the difference of baselines divided by h converges in the extended reals. Group edges whose differences are O(h); distinct groups have eventually disjoint intervals of labels. For each group the number of its incident edges at a vertex must be the same for all vertices: two pins anywhere have o(n) differences between their whole nearest-neighbor palettes, whereas their counts in that group's intervals are m times the respective incident-edge counts plus o(n). Each occupied group has positive count at all vertices, and there are two edges at each vertex. Thus either there is one group or there are two alternating groups. If there are two, each group has palette size m+o(n), by lower bounding both sizes from a pin and using the total size 2m+o(n). They give one partner per pin in two nonparallel directions, which is impossible by the first consequence above.

Now there is one group. Pass to limits of (b_i−b_0)/h, denoted β_i, and of all centered and h-scaled clusters in Hausdorff distance and empirical law. Let H_i denote the Hausdorff limits; some has diameter 1. After centering nearest-neighbor squared distances by b_0 and scaling by h, every pin in every H_i has the same probability law because the original lists nearly agree. All values are bounded, so we may use its first two moments. Write d_l and d_r for the limiting vectors from either adjacent cluster to c_i. As in the [two-partner expansion](near-floor-limits.md), the law at a pin P in H_i is an equal mixture of two real laws with translations 2d_l·P and 2d_r·P. Their other terms do not depend on P. Consequently H_i lies on a line orthogonal to d_l+d_r, and on this line the second moment is a quadratic with positive leading coefficient since d_l,d_r are nonparallel. Hence H_i has at most two points. For any nonsingleton H_i, the original cluster itself satisfies Δ(A_i)/|A_i|→1 and its diameter divided by h has a positive limit. The previous limit theorem applied to that cluster gives equal masses at its two limit points. Its center is 0. By equality of internal pinned laws across all clusters at scale h, all H_i are thus antipodal pairs of the same diameter, which is 1 by the definition of h. The line orthogonal to d_l+d_r is tangent to the limiting circumcircle at vertex i.

For clarity, write a pin in H_i as u_i times the counterclockwise unit tangent at i, where u_i=±1/2. Set λ=2R sin(2π/k)>0, with circumradius R. The centered and scaled squared distance along edge i, for pins with tangent offsets u_i and u_(i+1), is
~~~text
β_i + λ(u_(i+1)−u_i).
~~~
This follows from the two equal tangent projections of the limiting edge vector. Thus the mean of the common nearest-neighbor law is (β_(i−1)+β_i)/2. At vertex i the difference of second moments between the plus and minus pins is λ times a nonzero constant times β_(i−1)−β_i: in the mixture, the right partner has shift −λu_i, the left partner shift +λu_i, and each random neighbor offset is centered. It follows that all β_i equal β_0=0. The only limiting labels in the band are now −λ,0,+λ.

Split each cluster into two by its h-scaled tangent offsets, at points −1/2 and +1/2. The resulting 2k subclusters have size m/2+o(n), diameter o(h), and each pin sees exactly one partner subcluster in each of the extreme microbands −λ,+λ. The two directions point toward the two different neighboring macrovertices and are nonparallel. To check saturation, a pin sees m/2+o(n) labels in each extreme microband and m+o(n) in the middle; their sum is 2m+o(n), the total for the nearest-neighbor band. Thus the extreme palettes each have size m/2+o(n). The one-partner comparison at the maximum diameter of the new subclusters gives the contradiction.

## The antipodal pair

Write A_0,A_1 for the two clusters and e for the unit vector from c_0 to c_1, with separation L tending to 1. Let R_1 be the maximum width of either cluster's projections along e. All cross squared distances differ from L² by O(R_1+h²). The cross palette has m+o(n) labels, as do its pinned rows. For either cluster the mean comparison and centroid expansion give
~~~text
R_1 ≤ o(R_1+h²)+O(h²),     hence R_1=O(h²).
~~~
Indeed the projection term is multiplied by 2L, bounded away from zero, and each quadratic remainder is O(h²).

Scale tangent offsets by h and radial offsets by h² about each centroid, passing to convergent subsequences. At tangential scale h, the centered and h-scaled planar cluster limits lie on a line; a nontrivial one must be an equally weighted antipodal pair by the earlier limit classification applied within that cluster, whose own distance count is asymptotic to its size. The internal palette comparison implies both clusters have the same two tangent offsets ±1/2 with equal masses; a collapsed cluster would have no positive-distance mass. At the anisotropic scale, write limiting pin offsets as (u,ρ) with u=±1/2. After subtraction of L² and division by h², the cross squared distance tends to
~~~text
2(ρ_1−ρ_0) + (u_1−u_0)^2.
~~~
Radial and tangent empirical offsets are centered and bounded. The mean of this expression from a pin in either cluster is a nonzero linear function of its radial offset plus a quantity depending only on u². All pins in the same cluster have the same limiting law, and u² is fixed, so the radial offset is constant there. Centering gives zero. This applies to the whole Hausdorff limit, not just empirical-typical pins.

Split the two macroclusters by tangent sign into four subclusters. Their maximum diameter u tends to zero with u=o(h), and each has m/2+o(n) points. There are two saturated cross bands in the scaled labels, near 0 and 1, each of palette size m/2+o(n) by the same counting argument. Each pin has one partner subcluster in each band. The partner directions now tend to parallel ones, so the unrefined comparison cannot be used. Instead let R_2 be the maximum radial width of any of the four subclusters, still using e. For any fixed one-partner pair, the centroid separation vector has radial component bounded away from zero and tangential component O(h). The cross squared distances around its own centroid baseline have width O(R_2+hu+u²). Applying the mean comparison and expanding around the source subcluster gives
~~~text
R_2 ≤ O(hu)+o(R_2+hu)+O(u²),     hence R_2=O(hu).
~~~
It follows that the projection of each intra-subcluster difference p−p' onto either partner's centroid separation vector, in the sense of the dot product, is o(hu): the mean error is o(hu) and u²=o(hu).

Subtract the two separation vectors. Their tangential difference has size h+o(h), because the partners lie in the two different halves of the opposite macrocluster. Their radial difference is O(h²) by the first radial-width bound. Hence the tangential projection of p−p' is o(u), and the radial projection is O(hu)=o(u). This contradicts the choice of u as the maximum diameter. This eliminates the antipodal limit.

Compactness and uniqueness of the remaining diameter-one, centered circle now imply the convergence in the theorem for the whole sequence.

**Remaining obstacle.** In the uniform-circle case, dividing into finitely many arcs does not produce isolated bands with a fixed unique partner cluster for every pin. The cross-band saturation and radial refinements above therefore do not apply. Nothing here excludes a sequence approaching uniform arclength, or controls the full range Δ(A)≤Cn with C>1.

The [exact checker](verify_near_floor_scales.py) verifies the signed cycle rows and anisotropic expansion. It is not used in the proof.
