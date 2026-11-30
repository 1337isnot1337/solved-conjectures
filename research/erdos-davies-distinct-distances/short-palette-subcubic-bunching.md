# Exact short labels concentrate below the cubic scale

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Normalize diameter to one and centroid to zero, and put δ=(Δ−n+2)/n→0.

Fix 0<a<b. For any sequence r→0 with δ/r→0, the entire exact palette in [ar,br] can be covered by o(nr) intervals of length o(r³), uniformly in interval length. There are Θ(nr) distinct labels there, by the short-end palette estimate. Thus this is concentration of the **distance labels themselves**, not merely of the input projections. It neither gives a specified rate in the two little-oh terms nor excludes a near-minimal palette.

## 1. Normal closest-point projection controls short chord loss

Use any diameter-one completion L from the [squared slack bootstrap](completion-bootstrap.md). Every input has distance O(δ²) to its boundary. Instead of radial projection, select a nearest boundary point X_p. If its distance d_p from p is positive, the closed disk of radius d_p centered at p is contained in L. Every outward support normal at X_p must then point along X_p−p: inclusion of the disk and equality at the contact force equality in the support dot product. If d_p=0, select any outward normal. Thus
~~~
p = X_p − d_p u_p,   0 ≤ d_p ≤ Cδ²,
~~~
where u_p is a unit outward normal. This choice matters: the radial direction can be farther than O(r) from the needed normal.

For two inputs in a polar window of width O(r), their boundary projections remain in an O(r) polar window and their outward normals vary over an interval O(r), by the coarse curvature bound above Cδ, polar speed comparable to arclength, and the near-concentric bounds. Whenever their boundary arclength ℓ along that window is at least c r, their true distance satisfies
~~~
|p−q| = sin ℓ + o(r³),                           (1)
~~~
uniformly for fixed window and c>0. First compare the projected chord to sin ℓ. In boundary arclength coordinates v,w its squared length is the double integral of cos(θ(v)−θ(w)), where θ is a chosen normal angle. The integral is unaffected by the finitely or countably many arclength parameters at which a corner needs a choice. More directly it can be taken against the measure ρ(t)dt in normal angle, avoiding a choice at corners. The [parabolic theorem with the squared slack update](parabolic-curvature-rigidity.md) implies
~~~
θ(v)−θ(w) = 2(v−w)+o(r)
~~~
uniformly inside the window: for normal intervals of length comparable to r use its half-curvature conclusion, and for very short ones use 0≤ρ≤1 and then let their relative length decrease. The integrands for the completion and for a circle of radius 1/2 differ by o(r²), since both angular arguments are O(r). The squared chord difference is o(r⁴); division by the sum of the chord lengths, Ω(r), gives o(r³).

The unit direction of the projected chord is within O(r) of the tangent throughout the window, since it is the normalized integral of tangents over that boundary arc. Its dot product with each outward normal at its ends is therefore O(r). In the squared chord length, the linear change from the inward offsets is O(r²δ²), and the quadratic change is O(δ⁴). Division by Ω(r) gives O(rδ²+δ⁴/r)=o(r³), since δ=o(r). This proves (1). The ratio between arclength and polar gap is uniformly bounded above and below by absolute constants and tends to 1/2, by the support and concentric estimates.

## 2. Local triangles transfer the sharper error to exact labels

Partition the circle into O(1/r) angular cells of width at most r and consider an enlargement of each by a fixed multiple of r. Every enlarged cell contains Θ(nr) points and spans distances O(r) by the angular discrepancy and completion bounds. Its exact palette is O(nr) by the global short-end CDF estimate, irrespective of how many labels are repeated in that cell.

For each directed edge (p,q) of length in [ar,br] with p in a grid cell, q lies in its enlargement. In fact its polar gap is Θ(r), using the reverse triangle inequality for radial deviations of the projected short arc and the fact that any short chord joins rays whose angle is O(r). Choose a small arc offset past the ray of p on the side away from q, at angle between r and 2r from p. With the enlargement chosen large enough, this arc contains Ω(nr) permissible third vertices z in that same enlarged cell. The three boundary arclength gaps are all of order r: the polar separation bounds transfer to the projections (angular errors O(δ²)), then use the arclength bounds. After taking signs of the arclength differences, they obey exact additivity on the local arc. By (1), the nominal arclength arcsin of each short distance differs uniformly from its true boundary arclength by o(r³).

Choose w_n=o(r³) large enough to dominate the uniform errors in this triangle calculation, with w_n>0. Bin the exact labels by their nominal arclength arcsin(d) into width w_n bins in the range of lengths used by these local triangles. For a fixed integer B call a bin light when it has at most B labels. For fixed labels on the two sides incident to z or to any other specified pair of edges of the triangle, signed additivity leaves only a bounded number of candidate bins for the third nominal arclength (the absolute difference or sum, up to O(w_n)). For the edge (p,q) to have a light label, there are consequently at most O(B) choices for its exact length once the other two exact labels are given.

Within each enlarged cell apply the [popular-base triangle bound](popular-base-triangles.md) to its own set of m=Θ(nr) points and O(m) labels. For a fixed base label on (z,p) with at least τ m directed occurrences there, the remaining two labels form only O_B(m) possible ordered pairs with the third in a light bin. These triangles number o(m²) uniformly in the cell and base, for fixed B and τ. Summing the O(m) bases gives o(m³), and the less frequent bases contribute O(τ m³). Send τ to zero after n tends to infinity. Uniformity follows from that bound being uniform in all point sets of size m→∞; here nr→∞, since s_n+1=nδ→∞ by the earlier [additive surplus estimate](growing-cross-slack.md). Hence the eligible light-edge triangles number o((nr)³) per cell. The chosen Ω(nr) anchors per light edge give o((nr)²) light directed edges per cell. Summing over the O(1/r) first cells yields o(n²r) in total.

## 3. Remove incidence multiplicities

The global label multiplicity deficit, summed over all positive exact labels, is n(Δ−n+1)≤n²δ, because each label acts as a matching and can occur at most once in each row. Thus at most O(nδ)=o(nr) labels have fewer than n/2 ordered edges in the whole configuration. Since all light labels in [ar,br] together have only o(n²r) such edges, there are o(nr) light labels in that band. The heavy bins meeting the band are at most O(nr)/(B+1): a bin meeting the band is contained in a slightly wider fixed short band of O(nr) labels, since arcsin has derivative bounded near zero. (An endpoint of the originally chosen binning range can be extended by one bin.) Taking the limsup after dividing by nr, then B→∞, proves the number of nonempty bins in [ar,br] is o(nr). Conversion from nominal to actual lengths preserves the upper bound on widths.

**Remaining gap.** This advances the upper width at which strong short-label crowding is forced. A bin may still contain many distinct labels, and the argument relies on having angular samples and global label slack negligible relative to nr. It does not force dispersion at r comparable to or smaller than δ, nor does it rule out the exact configurations needed for a counterexample.

The [checker](verify_short_palette_subcubic_bunching.py) checks the squared chord perturbation and signed three-point arclength closure conditions with exact rational data.
