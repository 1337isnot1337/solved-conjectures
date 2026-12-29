# Disconnected contact graphs give infinitely many exact diameter minimizers

**Related work.** [Mingyu Jeong, Theorem 11](https://hexagonmath.org/pdf/2612.00324v1#page=26) has the same connectivity conclusion by contraposition. If one minimum-diameter packing has a disconnected contact graph, the order has infinitely many minimizing classes.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). This removes the interlocked-components case left in the [cut-width note](locked-cut-width.md).

**Proposition.** If an optimal unit-separated planar set has a disconnected unit-contact graph, its cardinality admits infinitely many incongruent optimal sets. In particular, at any order with finitely many minimizers, the contact graph of every minimizer is connected.

## Unit edges cannot cross between components

Any two distinct unit-length segments with no common endpoint are disjoint. Indeed if they meet, choose on each segment an endpoint no farther than one half from the meeting point. Their distance is at most one and is strictly less than one for a noncollinear crossing. If their supporting lines coincide, overlapping distinct unit intervals have endpoints at distance strictly less than one, since all endpoints are distinct. If the meeting is the endpoint of one segment, it also gives two distinct centers less than one apart. All these possibilities violate separation. Thus paths along unit edges in different components are disjoint as compact plane sets.

Every endpoint of a diametral pair is an extreme point of the convex hull: for its fixed opposite endpoint a nontrivial interior convex combination of distinct points at distance at most the diameter cannot have distance equal to the diameter, by strict convexity of the Euclidean ball. Let B be the set of all diameter endpoints in cyclic hull order. If a unit-contact component misses B, it can already translate freely for small distances, so assume every component meets B.

## The component labels on the diameter endpoints are noncrossing

Two distinct components cannot appear in alternating positions at four vertices of B. Otherwise take a unit-edge path within each component joining its two marked vertices. The paths lie within the convex hull and are disjoint by the preceding geometric argument. This is impossible for two paths joining alternating boundary points of a disk. For precision, if either path follows a portion of the hull boundary, move its internal vertices a sufficiently small distance toward the interior of the hull while leaving its marked endpoints fixed. The original compact paths have positive separation, so such polygonal perturbations preserve disjointness, and the perturbed paths meet the boundary only at their marked endpoints. Simplifying one path to an arc, the usual crosscut consequence of the Jordan curve theorem gives the contradiction. If the hull is a segment there are only two diameter endpoints and no alternating pattern.

It follows that some component's occurrences on B form a single interval in the cyclic order. To see it directly, cut the order at any position and choose the component whose first-to-last interval in the linear list has smallest length. If a different component has an occurrence strictly inside this interval, then either all of its occurrences are inside, contradicting minimality, or one is outside, giving the forbidden alternating pattern. A singleton automatically works. Since there is another component, the chosen interval is proper.

## The interval component can translate

When a proper block of vertices of a strictly convex polygon is consecutive, a line strictly separates it from the complementary block: take the chord through interior points of the two polygon edges at the transitions between blocks. No vertex lies on this chord, and the two boundary arcs lie on opposite sides. In the two-endpoint case, separate the two points directly. Apply this to the polygon on B, whose vertices are all extreme. This separates the diameter endpoints in the chosen component from all the others. It need not separate the entire component geometrically.

Translate that component a small positive distance along a normal pointing toward the opposite block. Every crossing diametral pair strictly shortens to first order, while all unit lower constraints across the cut are initially slack. All internal distances are preserved and the other upper constraints are slack. This is exactly the [one-side translation criterion](locked-cut-width.md#exact-criterion-for-translating-one-side). By optimality the diameter stays equal to its optimum, and a cross distance varies nontrivially, proving infinitely many incongruent optima.

Thus a bounded-multiplicity sequence for the original conjecture must be sought among connected unit-contact graphs, not merely among large components. Neither the result nor its proof excludes large connected rigid minimizers, so it does not solve the conjecture.
