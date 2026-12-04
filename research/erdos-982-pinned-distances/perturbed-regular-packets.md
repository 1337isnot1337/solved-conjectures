# A perturbation-stable packet criterion for Erdős #982

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution. Unlike the [regular-core criterion](half-regular-core-with-holes.md), this one can hold for sets with no exact equilateral triple or concyclic quadruple, and the number of sites per packet is arbitrary.

**Theorem.** Let v₀,…,v_(m−1) be a regular unit-radius reference polygon, m≥3, and put h=π/m. Suppose a strictly convex point set is partitioned into nonempty packets P_i, each within distance ε=h²/100 of v_i. In counterclockwise hull order, every forward chord with both endpoints in P_i is assumed to have direction within h/4 of the counterclockwise tangent to the unit circle at v_i. There is no minimum separation between points in one packet. Then some pin sees at least floor(n/2) distances. For odd m, every pin works. For even m, a successful pin exists in any packet of largest cardinality.

## 1. A discrete averaging observation that does not assume regularity

If A,B are disjoint consecutive blocks of the boundary of a strictly convex polygon, each pair x,y in B can tie from at most one pin in A. Its perpendicular bisector meets the polygon boundary in at most two vertices. If two distinct pins on this bisector are present, they must be on opposite sides of the line xy: on the same side the nearer pin would lie inside the triangle of the farther pin with x,y. So the pair and its two pins would alternate in cyclic order, impossible when both pins belong to A and both bases to B.

Accordingly if |A|=t and |B|=u, the average over pins A of distinct distances to B is at least

    u−binom(u,2)/t.

Every loss within a distance class of size b is b−1 at most binom(b,2); after summing over pins, each unordered pair is charged at most once. In particular an exceptional consecutive block of size u≤t+1 gives an average count at least u/2 even without any distance monotonicity inside that block. This observation can be used with several exceptional blocks at once if their distance lists are disjoint and the sum of binom(u,2) over them is at most t/2 times their total size. Disjoint lists are needed: the claim does not permit arbitrary merging of distance bands.

## 2. Distance bands for the reference polygon

The packets occur in their reference order and are consecutive blocks. Indeed the hull contains the origin in its interior: for any outward direction the maximal projection of the reference sites is at least cos h, and actual points in each packet give support at least cos h−ε>0. The angular neighborhoods of the reference sites are disjoint, by their separation versus ε. Angular order around an interior point is the hull order.

For pin p in P_i and x in P_j, put k=min(|i−j|,m−|i−j|). The distance |p−x| differs by at most 2ε from L_k=2 sin(kh). This includes k=0. Adjacent model distances differ by

    L_(k+1)−L_k = 4 sin(h/2) cos((k+1/2)h) ≥ 4 sin²(h/2) ≥ 4h²/π².

Since this is greater than 4ε, values for different k cannot coincide. Each positive k corresponds to at most two other packets and exactly one if it is the antipodal band of an even reference polygon.

## 3. Except at the antipode, each destination packet is injective

Let j≠i and let Δ∈(0,π] be the smaller angular separation of v_i and v_j. If the sites are not antipodal, then Δ≤π−h. The reference chord v_j−v_i has length ≥2 sin h; its angle with the tangent line at v_j differs from π/2 by (π−Δ)/2≥h/2. To check the angle formula, its projection onto the oriented tangent is sin(θ_j−θ_i) and the projection magnitude divided by chord length is cos(Δ/2). Consequently every unit forward chord direction d in P_j has reference dot product (v_j−v_i)·d of one fixed sign, with magnitude at least

    2 sin h sin(h/4) ≥ 2h²/π² > 2ε.

The sign is stable on replacing v_j−v_i by x−p for any x∈P_j, since the vector changes by at most 2ε. For x,y in forward packet order, the difference |y−p|²−|x−p|² is (y−x)·[(y−p)+(x−p)], with that same strict sign. Hence all distances from p to P_j are distinct. For a band containing two such packets, the union supplies at least half their combined cardinality, without needing to characterize cross-packet ties.

At the source packet P_i itself, the distances from p strictly increase on either side as one moves away from p. For three sites in packet order, the two forward chords belong to a cone of aperture h/2<π/2 and therefore have strictly positive dot product; the squared norm of their sum exceeds either individual squared norm. Reverse both chords on the other side. Thus the source packet contributes at least (|P_i|−1)/2 values.

## 4. Close both parities

For odd m there is no antipodal packet, so summing the disjoint bands gives at least (n−1)/2 at every pin, which implies the integer half bound.

For even m let A be any largest packet of size t. Its opposing packet B has size u≤t. All nonantipodal bands and the source contribute at least (n−u−1)/2 at each pin in A. The antipodal band is disjoint from these by §2. By §1 its average contribution over A is ≥u−binom(u,2)/t≥u/2. The combined average is therefore at least (n−1)/2, giving the claimed pin. This step counts exact ties and does not require the diametrically opposite packet to have any strict distance ordering at the chosen pin.

The assumptions apply to arbitrary finite multiplicities: place each packet in a sufficiently tiny angular arc on the unit circle about its reference site, then perturb each point independently by a sufficiently small amount. Strict convexity and the cone bounds are open, so a generic perturbation can remove every concyclic quadruple and every equilateral triple. This explains why the conclusion is not just a restatement of a regular-subpolygon or small circular-cover theorem. It remains a tightly controlled packet geometry; there is no proof that a counterexample decomposes into these packets or that arbitrary convex curves give the required band separation.

A numerical check stepped through 404,100 reference dot products at the two boundary directions of the cone for m≤900; the smallest tested magnitude was more than 20 times the allowed perturbation 2ε. The analytic inequalities above do not rely on the check. For context see [Erdős–Fishburn](https://link.springer.com/article/10.1007/BF02573998) on increasing runs and [Nivasch–Pach–Pinchasi–Zerbib](https://arxiv.org/abs/1207.1266) on general isosceles counts. The live entry and discussion were not accessible; no issue reservation or claim clock started.
