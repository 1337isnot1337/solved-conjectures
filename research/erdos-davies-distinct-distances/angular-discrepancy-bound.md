# A quantitative angular discrepancy bound near the linear distance floor

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This closes the high-discrepancy branch of the earlier [inverse theorem](angular-discrepancy-inverse.md), not the distinct-distances conjecture.

**Theorem.** Let an isosceles-free planar set of $n$ points be normalized to centroid zero and diameter one. Put $s=\Delta-(n-1)$, $\delta=(s+1)/n$, and let $D$ be its empirical angular arc discrepancy from the uniform circle. There are absolute constants $C,\delta_0>0$ such that for $\delta\le\delta_0$,
```math
D\le C\sqrt{\delta\log(2/\delta)}.
```
The discrepancy bounds the count error in every angular arc relative to the total number of points, not relative to the arc's expected count.

## 1. The shortest band balances even sparse occupancies

Work along a putative near-floor sequence and rescale the reference circle to radius one. Suppose the points are within ε/k of a regular k-gon, or of two rotated copies with relative phase t/k turns, 0 < t ≤ 1/2. Assume k → ∞, ε → 0, and (s+1)k/n → 0. In the two-copy case of this section assume t is bounded below by a positive constant. The empirical phase law of all points is asymptotically uniform by [near-floor circular rigidity](finite-near-floor-limits.md); shifting each point to its assigned slot does not affect this weak limit. In particular, arc counts are uniform up to o(n), uniformly in the location of an arc.

Include the self-distance zero in every pinned row and in the global palette. Each row has n distinct labels and misses exactly s global labels. For any interval, counts in two rows therefore differ by at most s; each row's count in that interval differs from the global count by at most s.

The interval [0, 2ε/k] contains exactly the distances to the pin's own cluster, including zero. In fact the separation of distinct slots is Ω(1/k), while each point-to-slot error is at most ε/k = o(1/k). Thus if mᵢ denotes an occupied cluster size, |mᵢ−mⱼ| ≤ s for all occupied slots. There are at most 2k slots, so their largest occupancy is at least n/(2k). Consequently all occupied cluster sizes are asymptotic to the maximum, uniformly, and tend to infinity. This inference does not require any lower density of occupied slots.

In the single-grid case the number of occupied slots tends to infinity by the uniform angular limit. Its point-weight law differs in total variation by o(1) from the uniform law on the occupied slots. Since k = o(n), this contradicts the [sparse angular grid transfer theorem](sparse-phase-stability.md#geometric-transfer-even-if-most-grid-slots-are-empty). That theorem is needed here: short-band counts balance occupied slots but do not fill the empty ones.

## 2. Two separated phases are impossible without filling empty slots

Now suppose t also stays bounded away from 1/2, and both phases are occupied. On signed separations in turns, within-phase offsets form the subgroup with mesh 1/k, and offsets from the first phase to the second form its translate by t/k. After folding a signed angle to its unsigned angle, every cross offset whose unsigned angle is in [π/8, 7π/8] has a unique signed representative from the first phase to the second. Distinct folded offsets, including within-phase ones, have separation at least
```math
\frac{2\pi}{k}\min(t,1-2t)
```
on this range. Indeed, before folding one compares the residues 0, t, −t modulo one mesh interval, and two representatives with the same signed residue are a full interval apart. Passing to unit-circle chord lengths preserves a lower bound of order 1/k on this compact angular range, including the comparison with offsets just outside its ends. Perturbing endpoints changes a chord by at most 2ε/k. There is therefore an exclusive distance band for every such cross offset. Each pin has exactly one possible partner slot in the other phase for that band, though the slot might be empty.

There is at least one occupied cross edge in that range. Choose a pin in the phase of smaller total mass. The opposite phase has mass at least n/2, whereas the omitted angular arcs have mass n/4 + o(n) in the entire set. A band containing such an edge contains at least the occupancy of its partner cluster, itself at least a constant times n/k by Section 1. Since s = o(n/k), this band must contain a distance from every pin. The two occupied slot sets are therefore translates of each other by this band's signed offset, with a bijection of the occupied slots. By the short-band balance, the two phases each have total point mass n/2 + o(n).

Let Aᵢ be a cluster of maximum diameter h > 0, positive by the growth of the occupancies. Its opposite phase has total mass n/2 + o(n). After excluding nonbulk angles, there is still n/4 + o(n) of opposite mass. Pick one occupied partner there and exclude additionally an arc of radius π/8 centered at its slot; this discards at most n/8 + o(n). We obtain two actual partner slots j₁, j₂ whose angular separation is bounded below, and whose ideal chord directions from i have sine of their relative angle bounded below. The latter follows since the chord direction modulo π is the mean of the endpoint angles plus π/2. The actual centroid chord directions have the same uniform bounds for large n, since the fit is o(1) and the chords have length bounded below.

Fix one such partner j and two pins p, p′ in Aᵢ. The two lists of squared distances into Aⱼ have the same size mⱼ. Their entries are distinct, and their symmetric difference has size at most 2s by exclusivity and comparison to the global palette. Both lists lie within O(h) of the common baseline |cᵢ−cⱼ|², where cᵢ, cⱼ are the cluster centroids. Thus comparison after cancellation gives a difference of means O(sh/mⱼ) = o(h). By the squared-distance identity this difference is
```math
2(p-p')\cdot(c_i-c_j) + |p-c_i|^2-|p'-c_i|^2.
```
The last two terms contribute O(h²) = o(h). Using both partners gives two uniformly independent projection bounds |(p−p′)·(cᵢ−cⱼᵣ)| = o(h). Hence |p−p′| = o(h) uniformly, contradicting the choice of h.

## 3. Apply the inverse theorem

If the stated discrepancy bound fails, take a sequence with δ → 0 and D/√(δ log(2/δ)) → ∞. The inverse theorem gives a common-radius two-grid fit with k → ∞, k = O(1/D) and errors o(1/k). The radius tends to 1/2 in the diameter-one normalization, so rescaling it to one preserves the error order. Also (s+1)k/n = δk = O(δ/D) = o(1). Passing to a subsequence, the two phases have a mesh-relative separation t in [0, 1/2] tending to a limit.

- If one phase is empty, the fit is already to a single grid.
- If t → 0, move the second phase to the first, at cost o(1/k). Use the single-grid argument.
- If t → 1/2, move the second phase to the half-step, at cost o(1/k). The union is a regular 2k-gon and the single-grid argument still applies.
- If the limit is strictly between zero and 1/2, Section 2 supplies the contradiction.

This proves the bound.

**Remaining gap.** These arguments require near-minimal palettes and control the angles only down to a mesoscopic discrepancy scale. They do not exclude lower-discrepancy sequences with Δ/n → 1, nor do they prove a superlinear bound. The [integer checker](verify_short_and_cross_bands.py) checks the folded offsets and pinned-budget identities. It is not a proof of the asymptotic statements.
