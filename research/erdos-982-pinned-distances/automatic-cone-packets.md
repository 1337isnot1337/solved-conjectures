# Convexity can replace the tangent-cone assumption in the packet method

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution.

**Theorem.** Let a strictly convex point set occupy nonempty packets P_i in disks of radius h²/100 about the reference vertices of a unit regular m-gon, where m≥5 and h=π/m. No direction condition is imposed on any packet's chords. Take a largest packet A of size t. Let u be the total size of the two reference packets at the largest *non-antipodal* folded angle from A. If u≤7t/4 then the Erdős half bound holds. More generally it is enough that

    u/2 − ut/(t+u−1) ≤ [t−(t mod 2)/t]/4.

For an even reference, the exactly antipodal packet is handled separately and may have any size at most t. There is also a separate theorem below for nonsymmetric reference polygons with no angular-cone or packet-size-balance hypothesis.

## 1. Automatic convex cones and the exceptional band

The disjoint distance bands and cyclic packet order from [the previous packet note](perturbed-regular-packets.md) still apply. A forward chord in P_i is bracketed by the direction of a chord from the preceding packet to its first endpoint and a chord from its second endpoint to the following packet. Indeed these three chords are successive edges in cyclic order in a convex subset of four vertices. The reference directions of the bracketing chords are at ±h to the counterclockwise tangent at v_i. Each actual chord vector differs from its reference vector by at most 2ε, with ε=h²/100, and the reference vector has length 2 sin h. Thus its directional error is at most arcsin(ε/sin h)≤h/20, using sin h≥2h/π and arcsin z≤2z for 0≤z≤1/2. A forward chord of P_i must then lie within 21h/20 of the tangent at v_i. The small positive angular difference between the bracketing chords is the one selected by their cyclic order in the convex quadrilateral, since two such directed edges turn by less than a full turn. This gives a cone of aperture 21h/10<π/2 for m≥5.

As before, on each side of a pin its own packet distances strictly increase. In the other packets distinct from the farthest two folded bands, a direct projection gives strict monotonicity from a pin as well. In fact every folded angle Δ≤π−3h is safe: the reference chord's direction makes an angle with the tangent line at the other site that is separated from perpendicularity by (π−Δ)/2≥3h/2. Allowing the automatic cone leaves margin at least 9h/20. The dot product with a unit forward chord direction therefore has fixed sign and magnitude at least 2 sin h sin(9h/20)>2ε. Perturbing the pin and destination by 2ε cannot change the sign. For odd m the largest folded angle is π−h; this is the only possibly unsafe band. For even m the two largest folded angles are π and π−2h; the former is a one-packet band. All other bands supply at least half their cardinality, since each comprises at most two packets individually seen injectively.

## 2. Count exceptional bands by an average reciprocal

For any consecutive source packet A, and **any** subset B of vertices outside A, each unordered pair of bases from B can tie at most once over pins in A. The earlier proof of the disjoint-block observation already gives this stronger formulation: if two pins lie on the bisector then the two pins alternate with the two bases in circular order, which cannot happen with both pins in a single block disjoint from the bases. In particular the two unsafe destination packets for an even regular reference can be treated as one set even though the antipodal packet sits between them.

If |A|=t, |B|=u, and I_p counts equidistant unordered pairs in B from p, Cauchy–Schwarz on distance-class sizes gives d_p(B)≥u²/(u+2I_p). Since the sum of I_p over A is at most binom(u,2), convexity of the reciprocal yields

    mean over p in A of d_p(B) ≥ ut/(t+u−1).

For u=0 use zero. An antipodal packet of size at most t therefore contributes at least half its size on average, even if it is highly nonmonotone.

At the j-th pin in A (j=0,…,t−1), the cone gives at least max(j,t−1−j) distances to A itself. Their mean is

    (t−1)/2 + [t−(t mod 2)/t]/4.

The surplus in the second term absorbs the possible deficit of the combined two-packet unsafe band precisely under the displayed hypothesis. Summing distinct bands now gives at least (n−1)/2 on average over A, which suffices for the desired integer count.

For the simpler condition u≤7t/4, the unsafe deficit is at most (21/88)t: discard the −1 term by bounding u/2−ut/(t+u−1)≤u/2−ut/(t+u), and the latter is nonpositive for u≤t and increases on u≥t. The source surplus is at least (t−1/t)/4, which covers (21/88)t for t≥5. For t=1,2,3,4 the maximal u allowed is 1,3,5,7, with unsafe deficit no larger than 0,0,5/14,7/10, respectively, each covered by the source surplus. The exact inequality notably **does not** close the equal-size packet case for large t: u=2t costs asymptotically t/3, while the guaranteed source surplus is t/4.

## 3. A generic-reference packet theorem

Let v₀,…,v_(m−1) instead be an arbitrary strictly convex reference polygon with outward turns strictly less than π/2 at each vertex. Suppose at each reference pin its distances to the other reference vertices are pairwise distinct. There exists ε>0 depending only on the reference polygon, such that every strictly convex set with nonempty packets of arbitrary sizes inside ε-disks about these reference sites satisfies the Erdős bound. One may weaken the reference conditions to requiring the turn and distinctness properties only at the site of some largest packet.

Choose ε small so the packet order is preserved (use a disk about some fixed interior point of the reference hull and openness of the separation of the radial sectors). Positive gaps in the finite list of reference distances at the selected source separate all its destination lists from one another and from the source packet, by the triangle inequality. In the source packet the same convex bracketing by adjacent reference packets confines chord directions to an angle less than π/2, since as ε tends to zero the limiting aperture is the reference outward turn. Thus own-packet distances supply at least (t−1)/2 at each pin. No tangent or monotonicity assumption is needed for any destination packet: each has size u≤t by maximum choice, so the reciprocal estimate supplies u/2 on average. Sum disjoint lists to finish.

This illustrates why band collisions rather than generic placement are a key obstacle. When the reference is exactly regular, the two far packets share a band and their combined size can approach 2t; a proof for that dense symmetric situation needs more than the elementary reciprocal bound. The results here give no reduction from unrestricted convex polygons to a packet model. A check of the 7/4 inequality for t≤10,000 agreed with the symbolic proof. See [Erdős–Fishburn](https://link.springer.com/article/10.1007/BF02573998) and [Nivasch–Pach–Pinchasi–Zerbib](https://arxiv.org/abs/1207.1266) for the unrestricted conjecture context. The live entry and discussion again failed to load.
