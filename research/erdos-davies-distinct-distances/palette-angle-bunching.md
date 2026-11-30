# An annular counterexample must bunch its popular distance labels

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This derives an angular **palette** covering conclusion, rather than assuming a fitted angular grid for the **points**.

Normalize a sequence of isosceles-free planar sets A to lie within radial error h of the unit circle, where h>0 tends to zero. Assume the empirical distribution of their angular phases converges weakly to a nonatomic probability on the circle. Suppose Δ(A)≤Cn. Convert every exact distance d to a folded nominal angle
~~~text
θ(d) = 2 asin(min(d/2, 1)), in [0,π].
~~~
Partition this interval into half-open bins of width h, with the last bin containing the endpoint. Count distinct distance labels, not edges, in each bin. A distance is δ-popular if at least δn ordered edges realize it.

**Theorem.** For any fixed δ>0, only o(n) angle bins contain δ-popular labels. More strongly, for each fixed B, only o(n) δ-popular labels belong to a bin containing at most B labels of the whole palette. In the near-floor regime Δ/n→1, the conclusion holds for the whole palette, after the normalization supplied by [circular rigidity](finite-near-floor-limits.md).

## 1. Folding three chord angles gives a bounded list of bins

For any fixed cutoff τ>0, call d bulk if τ≤d≤2−τ. Write the true point phases of a triangle as φ_a, φ_b, φ_x. The distance between radial projections onto the circle differs from the corresponding distance by at most 2h. On a compact interval away from the diameter, the transformation θ has bounded derivative. Thus for a bulk side, its nominal angle differs from the true folded phase difference by O_τ(h). Representatives of the true phase differences satisfy
~~~text
(φ_b−φ_a) + (φ_x−φ_b) − (φ_x−φ_a) = 0 mod 2π.
~~~
If r=|a−b|, u=|a−x|, and v=|b−x| are all bulk, then θ(v) therefore lies within O_τ(h) of a folded value of one of ±θ(u)±θ(r). For fixed r,u, these form at most four centers. Folding the circle is Lipschitz for circular distance, so only O_τ(1) angle bins of width h are possible for v. This holds with arbitrary overlaps of the chord bands.

For comparison, if r tends to zero, then r itself still has bounded derivative for θ, so only u and v need be kept bulk. When r/h tends to infinity, the two potential angle locations are displaced from θ(u) by approximately ±r but each admissible interval has width O_τ(h), not O(r). This is finer than the ordinary triangle-inequality window for short bases.

## 2. A popular base cannot send substantial mass into light bins

Call v light if its angle bin contains at most B exact labels. For fixed bulk r and u, Section 1 gives at most O_τ(B) light choices of v when all three sides are bulk. Thus for this r there are only O_(τ,B,C)(n) candidate pairs (u,v). If r is η-popular, for fixed η>0, the [popular-base energy bound](popular-base-triangles.md) says that these pairs cover o(n²) ordered triangles at that base. The estimate is uniform in the choice of η-popular r and of the candidate set.

Summing over at most Cn η-popular bases yields o(n³) ordered triangles with these conditions. Bases that are not η-popular have at most Cηn² ordered segments in total, and each gives at most n triangles. Finally any of the three sides can be nonbulk only on o_τ(1)n³ ordered triangles in the following iterated sense: the limsup of this fraction tends to zero as τ→0. Indeed, small or nearly diametral distances force angular separations into short arcs about the given phase or its antipode, respectively, with arc widths tending to zero as τ→0 after h→0. A nonatomic limit on the compact circle gives uniformly small mass in all short arcs. To see uniformity, cover the circle with finitely many slightly longer arcs whose endpoints have zero limit mass, or extract a convergent sequence of centers of any allegedly heavy shrinking arcs and use a small fixed arc around the limiting center. This argument also handles distances exceeding two when h is positive.

Every directed edge of light length v is the (b,x) side of exactly n−2 ordered triangles. Thus its global fraction among edges is bounded in limsup by Cη plus a term tending to zero with τ. Send first n and then η,τ to their limits. We conclude that only o(n²) directed edges have light lengths. In particular only o(n) such lengths can be δ-popular. The other bins number at most Cn/(B+1). Taking B arbitrarily large proves the covering statement for δ-popular labels.

## 3. In the near-floor case this controls the whole palette

When Δ=n−1+o(n), the total deficit from the maximal oriented multiplicity n satisfies
~~~text
sum_d (n−k_d) = n(Δ−n+1) = o(n²).
~~~
Here k_d is the number of directed edges at d; the matching property gives k_d≤n. Hence all but o(n) lengths are δ-popular, for every fixed δ<1. The earlier [circular rigidity](finite-near-floor-limits.md) and rescaling give weakly uniform angles, so the theorem controls the full palette. One can choose h to be the actual maximal radial error, or any positive larger error tending to zero if the points lie on the circle exactly.

## 4. Thickness-scale crowding of the points themselves

In the near-floor case the entire point set, not merely most points, can be covered by o(n) angular arcs of length O(h), or equivalently meets o(n) bins of the fixed angular h-mesh on the full circle. This conclusion holds even if h is much smaller than 1/n.

Choose two pins with phase separation approaching a quarter turn, using the uniform circular limit. There is an absolute cutoff τ>0 such that every direction has folded separation from at least one of these pins bounded away from zero and π. For small h the corresponding exact distance is then bulk for a fixed positive cutoff (reduce τ if necessary). Its palette angle lies in one of the o(n) occupied bins. From that bin and the pin phase, the true target phase lies in one of two arcs of length O(h), by the same bounded-derivative estimate. The two pins together therefore cover the entire point set as claimed. Each arc meets only a bounded number of h-mesh bins. Consequently for every fixed B, all but o(n) points belong to bins with more than B points, whose Euclidean diameters are O(h) because the radial width is also O(h). This extends the earlier [annular packing](annular-packing.md) obstruction to the shell's own thickness scale in the near-floor regime. It does not estimate the new cluster sizes relative to the slack.

**Remaining obstacle.** Covering by o(n) angle bins at scale h does not give a fitted grid for point phases, either at that scale or at a finer one. It also allows many distinct, almost coincident lengths within each occupied bin. The next question is whether the bounded list of angle shifts in Section 1, holding for triangle edge labels at essentially every pin, can force additive structure after coarsening the palette without presuming that a bin is an exact color.

The [supporting checker](verify_palette_angle_bunching.py) verifies the folding identity exactly on finite angle grids and tests the stated bulk window with deterministic annular perturbations. It is not part of the proof.
