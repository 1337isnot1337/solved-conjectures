# Short chords improve the angular crowding scale

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This strengthens the angular covering conclusion of [palette-angle bunching](palette-angle-bunching.md). It does not solve the conjecture.

**Theorem.** Suppose a sequence of isosceles-free sets with n points has Δ = n−1+o(n). After the centroid and radius normalization of [near-floor circular rigidity](finite-near-floor-limits.md), let h>0 be any upper bound on the maximum radial error from the unit circle, with h→0. There are numbers ε→0 such that the entire angular projection meets o(n) bins of width εh. In particular the earlier O(h) angular covering scale can always be improved to o(h), without discarding exceptional points. The same conclusion may be phrased as covering all phases by o(n) arcs, each of length o(h) uniformly.

Use the folded separation β between true phases and the nominal angle θ(d) = 2 arcsin(d/2) of their exact length d. This formula is used only for small d. All limiting arguments below keep the short scale ρ fixed until explicitly diagonalizing. Constants in the geometric error bound will be absolute.

## 1. A short chord has radial error of second order in its direction

Write r₁, r₂ for the endpoint radii, and d₀ = 2 sin(β/2) for the unit-circle chord. The exact identity is
~~~
d² = (r₁−r₂)² + r₁ r₂ d₀².
~~~
If d, or equivalently β, is between constant positive multiples of ρ, divide the squared-distance difference by d+d₀. This gives
~~~
|d−d₀| = O(hρ + h²/ρ).
~~~
The same estimate holds for |θ(d)−β| because the inverse chord derivative is bounded near zero. The equivalence of d and β at this scale follows from the simpler bound |d−d₀|≤2h. In the ranges below their multiples of ρ are absolute. When h≤ρ², the angular error is O(hρ), compared with O(h) for a bulk chord.

## 2. The gain transfers to short exact labels

Fix 0<ρ<1/100. We prove that the palette labels with nominal angle in [ρ,2ρ] meet o(n) bins of width hρ. The bins count only distinct labels, not edges. Define a light bin to contain at most B labels, where B is any fixed integer.

Take an ordered pair (b,x) whose length v is in the indicated nominal interval and a light bin. Its true unsigned angle lies in [0.9ρ,2.1ρ] for large n. Choose a lift to signed phase angles with b at zero and x positive, reversing angular orientation if needed. Use anchors a whose angle lies in [−2ρ,−ρ]. The empirical phase law converges to uniform arclength, so there are at least cρ n such anchors, uniformly in the position and orientation of the arc, for large n at fixed ρ. All three true separations lie between 0.9ρ and 4.1ρ, and none wraps around or crosses the antipode. The same is true of the nominal angles with slightly larger fixed bounds. In particular, with base length r=|a−b| and other side u=|a−x|,
~~~
θ(v) = θ(u) − θ(r) + O(hρ).
~~~
This follows by applying Section 1 to each of the three sides and using the exact signed angular identity for the ordered lifts. The angular error constant is independent of ρ. For any fixed r,u there are therefore at most O(B) light exact labels v that can occur in these counted triangles.

If the base r is η-popular, meaning it has at least ηn directed edges for fixed η>0, the [congruent-triangle dispersion](popular-base-triangles.md) estimates the sum of squares of its side-pair multiplicities by o(n³), uniformly. There are O(Bn) possible light side pairs (u,v) for this r, and Cauchy–Schwarz bounds their triangles by o(n²), uniformly at fixed B and η. There are O(n) exact base labels. The less popular base classes contribute at most O(ηn³) triangles, including all possible shapes. First take n→∞, then η→0, keeping ρ and B fixed. The total number of counted triangles is o(n³). Each directed edge with a light short label contributes at least cρ n anchors. Thus there are o(n²) such directed edges.

For this near-floor sequence the total oriented multiplicity deficit of all positive lengths is n(Δ−n+1)=o(n²). In particular all but o(n) labels have at least n/2 oriented edges. Hence only o(n) of the short labels are light. The heavy bins number at most Δ/(B+1). The number of bins meeting any short label, divided by n, thus has limsup at most 1/(B+1) for every B. This proves the stated o(n) covering at width hρ.

## 3. Finitely many short pin rows cover every phase

Place a finite mesh of target pin angles with spacing at most ρ/20 around the circle. For each mesh angle choose an actual pin within ρ/20, possible for all sufficiently large n by the uniform angular limit. Every phase lies at true unsigned separation within [1.3ρ,1.7ρ] from at least one such pin: find a mesh angle close to the phase shifted by 1.5ρ. That pinned length has nominal angle in [ρ,2ρ] for large n, and its true separation differs from its nominal angle by O(hρ). A nominal bin at that pin thus maps to at most two arcs of length O(hρ) for the target phase. Using the finitely many pins at fixed ρ and the o(n) bin bound from Section 2, we cover **all** phases by o(n) intervals of length at most Cρh, with absolute C.

Choose a deterministic sequence ρ_j decreasing to zero. For each fixed j, the preceding proof yields a normalized count tending to zero of bins of width Cρ_j h that meet a point phase (an arc of that length intersects at most a bounded number of grid bins). Choose j=j(n) tending to infinity slowly enough that the normalized count still tends to zero. Taking ε=Cρ_j proves the theorem. This diagonalization does not give an explicit rate for ε.

**Remaining gap.** Angular concentration below the annular thickness does not itself give radial concentration on the same scale. The centers of the occupied angular bins may be far from a regular subdivision and may still support highly overlapping chord bands. Neither the local proof nor its diagonalization yields an unconditional gain in the lower bound on Δ.

The [supporting check](verify_short_angle_gain.py) verifies the squared chord identity and its two-term error inequality on exact rational polar coordinates. It is not used in the asymptotic proof.
