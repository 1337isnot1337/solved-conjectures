# A global budget for packet ties

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution.

**Theorem.** Let a strictly convex point set occupy nonempty packets of arbitrary sizes in disks of radius (π/m)²/100 about the vertices of a regular unit-radius reference m-gon, m≥5. Then its **average** pinned distance count is at least (n−1)/2, and hence some pin meets the Erdős half bound. No tangent alignment, packet-size balance, or exact regular subpolygon is required. This resolves the equal-size and unbalanced cases left open in the [automatic-cone note](automatic-cone-packets.md).

## 1. Abstract packet criterion

Partition a strictly convex polygon into consecutive packets of sizes a_i. Assume that for every packet taken as a source the following conditions hold.

- At its j-th pin (0≤j<a_i), own-packet distances supply at least max(j,a_i−1−j) values.
- The other packets are grouped into bands of one or two packets each. At any pin in the source, the bands' distance lists are disjoint from one another and from positive own-packet distances. A good band supplies at least half its cardinality at every pin. The other bands can be arbitrary.
- Form a graph on the packets by joining the two destination packets in each two-packet band not known to be good. Count each such band's occurrence: no unordered pair is used twice, and the graph has maximum degree two. Exceptional one-packet bands are allowed without any graph edges.

Under these hypotheses the average pinned distance count is at least (n−1)/2.

For any distance class of size r≥1,

    1 ≥ r/2 − binom(r,2)/6,

because the difference is (r−3)(r−4)/12. In an exceptional band of u vertices the number of distances is thus at least u/2−I/6, where I counts equal-distance unordered base pairs within that band at the pin. If a two-packet band has two singleton destinations, its contribution is already at least one, so omit it from the tie budget entirely.

We use an exact convexity restriction. If two distinct pins are both on the bisector of a pair x,y, then the pins lie on opposite sides of line xy; otherwise the closer pin lies inside the triangle of the farther pin with x,y. Thus the pins alternate with the bases in boundary order. Consecutiveness now gives both charging rules:

1. A base pair in one destination packet can contribute at most once in total over all pins outside that packet. Two such outside pins would both be on the same complementary arc between x,y and could not alternate. Hence ties of this kind over all exceptional bands cost at most ∑ binom(a_i,2).
2. A base pair in two different destination packets can contribute to only one source packet by uniqueness of the graph edge, and at most once within that consecutive source by alternation. Thus cross-packet ties cost at most T', the sum of a_j a_k over graph edges jk except edges with two singleton endpoints. This counts across all pins at once, not independently for each source.

Put Q=∑a_i² and let o count packets of odd size. For source packet i the sum of max(j,a_i−1−j) over its pins is a_i(a_i−1)/2 plus (a_i²−(a_i mod 2))/4. Summing the surplus therefore gives (Q−o)/4. The total tie budget is at most (Q−n)/2+T'. Applying the integer class inequality and summing the bands gives

    ∑_p d(p) ≥ n(n−1)/2 + [2(Q−T')+n−3o]/12.

The numerator is nonnegative, including when many packets have size one. Indeed let T include all graph edges, and let s₁ count singleton packets. The degree-two identity is

    2(Q−T) = ∑_(jk edges) (a_j−a_k)² + ∑_j (2−deg(j)) a_j².

Each edge incident to exactly one singleton contributes at least one in the first sum. Each edge joining two singletons contributes two when T is replaced by T'. The second sum supplies one per missing degree incidence at each singleton. This pays two units for each singleton: 2(Q−T')≥2s₁. Meanwhile n−3o≥−2s₁ because any other odd packet has at least three elements. This proves the abstract criterion.

## 2. Apply to arbitrary near-regular packets

The [distance-band separation and automatic-cone proofs](automatic-cone-packets.md#1-automatic-convex-cones-and-the-exceptional-band) rely only on convexity and the disk bound. They give the own-packet condition, and injectivity in each destination packet at folded angle ≤π−3h, h=π/m. Such a band supplies at least half its combined cardinality. The possible exceptional bands are:

- For odd m, the two packets at the largest folded angle, π−h.
- For even m, the two packets at π−2h, and the one packet at π.

Index cyclically and set r=(m−1)/2 in odd order or r=m/2−1 in even order. The possible two-packet band from source i is {i−r,i+r}. An unordered pair cannot appear twice: a repetition with swapped endpoints would require 4r=0 modulo m. In odd order 4r≡−2, and in even order 4r≡−4, both excluded for m≥5. Each packet is a destination in at most two such bands, so the graph has maximum degree two. The abstract criterion applies, with no restriction on packet sizes. In particular the exactly antipodal band in the even case shares the same within-packet tie budget, rather than requiring a separate size hypothesis.

## 3. Why this is new relative to the last attempt, and what remains

The local reciprocal bound treated each source separately. Two far destination packets of size t then consumed a worst-case deficit of about t/3 for each source pin, larger than the source's guaranteed surplus t/4. The global argument uses two different ingredients: an integer inequality tight at classes of size three and four, and the fact that a base pair inside a packet cannot be charged across two *different* source packets. No optimizing of the previous size threshold alone gives the displayed all-size result.

The structural challenge for unrestricted convex polygons is to produce a consecutive decomposition with sufficiently disjoint distance bands and a sparse interaction graph, or to charge overlap across bands without losing the surplus. Neither follows from the proof. In particular the [sharp increasing-run limitation of Erdős–Fishburn](https://link.springer.com/article/10.1007/BF02573998) prevents replacing this accounting by a universal single run of length half. The present proof is not a new general coefficient bound. Compare [Nivasch–Pach–Pinchasi–Zerbib](https://arxiv.org/abs/1207.1266) for the unrestricted isosceles method. The direct problem entry and discussion did not load in this check.

The final arithmetic inequality was also checked for all 349,184 size assignments with entries 1 to 4 and reference orders 5 to 9. The graph identity proves it for all sizes and orders in scope.
