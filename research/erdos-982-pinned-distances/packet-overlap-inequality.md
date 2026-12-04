# Account for overlaps without requiring disjoint distance bands

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution. This simplifies and strengthens the previous [global packet-budget criterion](global-packet-tie-budget.md): the degree-two graph assumption and injectivity of target packets are dispensable. Overflows are instead measured by the actual number of packets represented at a distance.

## 1. Overlap inequality for arbitrary consecutive packets

Partition a strictly convex n-gon into nonempty consecutive packets P_i of sizes a_i. Assume that at the j-th pin p of its packet, the number of positive distances to that packet is at least max(j,a_i−1−j), with indices starting at zero. This follows, for example, when all forward chord directions of each packet lie in a cone of aperture less than π/2.

For p∈P_i and each positive radius λ, let r_p(λ) count the *other* packets containing at least one site at that radius. Define

    X_p = ∑_λ max(r_p(λ)−2,0),
    Y_p = number of positive radii occurring both in P_i and outside P_i.

Let o count odd-size packets. Then

    ∑_p d(p) ≥ n(n−1)/2 + (n−o)/4 − (∑_p X_p)/2 − ∑_p Y_p.       (1)

**Proof.** Fix a destination packet Q of size b. Sum, over pins outside Q, the losses between b and the number of distances to Q separately. Every loss can be charged to an unordered pair of sites of Q equidistant from that pin. For each base pair x,y in Q there can be at most one such pin outside Q: if two pins lie on their bisector, one on either side of line xy, they alternate with x,y in cyclic order. They must indeed be on opposite sides because otherwise the nearer would lie inside the triangle of the farther with x,y. But both outside pins lie in the complementary arc to the consecutive block Q, making alternation impossible. Thus total within-destination losses, summed over all Q, are at most

    ∑_i binom(a_i,2) = (∑_i a_i²−n)/2.

For a single pin p∈P_i, the sum of separately counted destination lists is ∑_λ r_p(λ). The union of these outside lists has size at least half this sum minus X_p/2, since 2 ≥ r−max(r−2,0) for each nonempty radius. In adding the own-packet list to this union one loses exactly Y_p. Finally, summed over all pins of a source packet of size a, the own-packet contribution is at least

    a(a−1)/2 + (a²−(a mod 2))/4.

This is the sum of max(j,a−1−j). Combine the own-packet baseline and half the outside incidences, which together give n(n−1)/2, then subtract half the destination losses and the two overlap terms. The quadratic terms cancel, leaving (1).

In particular the conjectured half bound holds if ∑X_p+2∑Y_p≤(n−o)/2. If there are no own-list overlaps and at most two outside packets at any distance, the average actually exceeds (n−1)/2 by at least (n−o)/(4n). The outside lists can overlap in arbitrary pair patterns: the same two packets can share values for many different sources, and there is no requirement that the pair assignments look like a matching.

## 2. Perturbation corollary with triple gaps rather than pair gaps

Let V=(v_i) be any strictly convex reference polygon with outward turn less than π/2 at each vertex. Suppose no reference site has three other sites at the same distance from it. Then sufficiently tightly clustered perturbations of V, with nonempty packets of arbitrary sizes and arbitrarily small spacing within each packet, satisfy the average bound (1) with X_p=Y_p=0.

For a quantitative spacing condition, let L be the smallest intersite distance of V. Let G be the minimum, over pins v_i and triples of distinct other sites v_j,v_k,v_l, of the spread (maximum minus minimum) of their three distances to v_i. Use infinity if no such triple exists. By hypothesis G>0. Choose the disk radius ε so that 4ε<min(L,G), and also small enough that the packet order and acute-aperture source cones follow by convexity. The latter holds by bracketing any forward chord in one packet between chords to adjacent packets, as in [the automatic-cone proof](automatic-cone-packets.md#1-automatic-convex-cones-and-the-exceptional-band): each bracketing direction tends to the appropriate incident reference side as ε tends to zero, and the outward turn is strictly below π/2. The cyclic order persists as the reference hull has an interior point and disjoint narrow angular neighborhoods at its vertices.

Every actual outside distance is within 2ε of its corresponding reference distance. Two outside packets can therefore overlap even if their reference distances differ, but three cannot all realize a common radius: their reference spread would be at most 4ε<G. Own distances are at most 2ε, whereas outside distances are at least L−2ε>2ε. This gives X_p=Y_p=0. In particular this applies to **nonregular cyclic references** with the stated turn condition, since a distance from a site of a fixed circle is repeated at most twice on that circle. The usable radius need not shrink to the smallest *pair* gap of reference distances.

## 3. A full-scope necessary condition, and the obstruction

Every strictly convex polygon has a partition into at most four acute-cone consecutive packets: group the outgoing side directions into four angular intervals of length π/2, with cuts avoiding all side directions. Convexity puts each group in consecutive cyclic order. Every forward chord within one packet is a positive sum of forward edges whose angles lie in an open cone of aperture π/2, so all its chord directions lie in a closed cone of aperture strictly smaller than π/2. Thus (1) can be applied to **any** polygon for each such choice of cuts.

If P were a counterexample, for every quadrant partition its overlaps would have to satisfy

    ∑X_p + 2∑Y_p ≥ (n−o)/2 + n       when n is even,
    ∑X_p + 2∑Y_p ≥ (n−o)/2 + 2n      when n is odd.

Indeed the total pinned count would lie below n(n−1)/2 by at least n/2 or n respectively. Here X_p simply counts distances supported by all three outside packets when four packets occur. Y_p is the collision between the source packet and another packet. These overlap lower bounds do not show a contradiction; in particular one cannot count just triple-outsider bands and ignore Y_p. The useful next step is to control the two overlap terms jointly, or recover unused surplus by tracking the actual within-destination losses instead of replacing them with the full pair budget.

An integer-arithmetic check of inequality (1) on 800 pseudorandom lattice convex hulls and a quadrant partition found no violation; the sample was only a sanity check, not evidence of an overlap upper bound. The [unrestricted isosceles method of Nivasch–Pach–Pinchasi–Zerbib](https://arxiv.org/abs/1207.1266) and the [Erdős–Fishburn run theorem](https://link.springer.com/article/10.1007/BF02573998) remain comparison points. The direct Erdős Problems entry and discussion did not load.
