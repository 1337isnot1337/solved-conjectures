# A four-edge port-pair certificate for arbitrary interfaces

**Status:** self-audited transfer lemma for [Erdős–Gyárfás](https://www.erdosproblems.com/64), [tracking issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296). It extends the [extremal-slab port argument](LINEAR-FORCED-INTERVAL-PORT-BOUND.md) without presuming any extremal forced word. There is no general resolution, independent review, or priority claim.

## Counting physical paths instead of only port pairs

Let Z be a simple bipartite graph with each internal degree two or three and with no 4- or 8-cycle. Mark k vertices on the right of internal degree two (not necessarily all such vertices). Write t for the number of right vertices. Let h count the degree-three left vertices adjacent to one or two of the marked right vertices. Write p for the number of unordered marked pairs joined by at least one simple four-edge path in Z.

For a right vertex v, group the marked endpoints other than v according to which left neighbor of v they meet. No right vertex other than v belongs to two such groups: that would be a 4-cycle. Thus an unordered choice of two marked endpoints from distinct groups gives a physical simple four-edge path, and every such path is obtained this way from its unique middle vertex. If f(v) is the number of nonempty groups and J the number of vertices with f(v)=0 or 3, then the total number W of these paths, counted without orientation, is at least the sum of the binomial coefficients from the f(v) groups. As in the preceding port proof the sum of f(v) is 2k+h. Since f(v) is at most three, the identity that binomial(f(v),2) minus f(v) plus one equals 1 at f(v)=0 or 3, and 0 otherwise, gives

`W ≥ 2k + h − t + J.`

Every marked pair has at most two such paths. If the endpoints share a left neighbor, a simple four-edge path cannot use that neighbor (otherwise it makes a 4-cycle); the remaining two left neighbors have at most one common right neighbor. If they do not share a left neighbor, the two-by-two array of possible left-neighbor pairs has at most one middle vertex per cell by no 4-cycle, and two opposite occupied cells would give an 8-cycle. This proves the multiplicity bound. If a pair has two paths, the two occupied cells share exactly one row or column. The paths share the outer edge on that side, and their two three-edge tails form an actual simple 6-cycle. Their other internal vertices are distinct: an additional coincidence would either put a common left neighbor at opposite ends or create a 4-cycle. Conversely a 6-cycle with a left vertex x, its antipodal right vertex b marked, and a marked right neighbor a of x outside the cycle gives the two paths by appending ax to the two three-edge arcs. This is a bijection between double-path pairs and such incidences (the cycle, x, a), because the pair admits at most two paths and determines the two tails and their common edge. Let η count these incidences. Then W=p+η and the exact useful bound is

`t ≥ 2k + h + J − p − η.`

In particular η≤p; it is zero if Z has no 6-cycle. Reflection gives the bound for left ports.

## Arbitrary seams

In a simple bipartite ambient graph with no 4-, 8- or 16-cycle, take disjoint sides A,Z and select edges from left outlets in A to right ports of internal degree two in Z. Let μ(a) be the multiplicity of selected edges at outlet a. Suppose every pair of distinct used outlets is joined by a simple 14-edge path **inside A**. Then selected receiver ports in Z are distinct: coinciding receivers with distinct outlets would close a simple 16-cycle, while coinciding both ends would be a duplicate edge. Take these receivers as the marked set, so k is the number of selected seam edges. Define C as the sum of binomial(μ(a),2) over outlets plus μ(a)μ(b) over unordered pairs of distinct used outlets not joined by any simple 10-edge path in A. Every four-edge port pair of Z must map to one of these exceptional configurations: a 10-edge path in A plus the four-edge path and the two seams would be a simple 16-cycle. Thus p≤C and

`t ≥ 2k + h + J − C − η ≥ 2k + h + J − 2C.`

When Z has no 6-cycle, the penalty is only C. Any clique of used outlets in the **10-edge and 14-edge** path compatibility graphs, taking one seam edge per outlet, gives C=0 for those selected ports and hence t≥2k+h+J for that subset. This is a direct transfer test for arbitrary interface geometry, not a claim that such a clique or complete 14-edge compatibility exists in a general counterexample.

The [independent replay](verify_general_port_pair_certificate.py) physically enumerates four-edge paths and marked hexagon incidences, separately counts neighbor groups, and checks the multiplicity identities even when more than one marked pair has a four-edge path. Attribution: [Gao–Huo–Liu–Ma](https://arxiv.org/abs/1904.08126) provide the general admissible-path background, and [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) and [MathLab](https://hexagonmath.org/pdf/2612.01080v1) address structural and restricted Erdős–Gyárfás routes. No priority claim is made for path-pair counting; the exact transfer and its assumptions are recorded for this campaign.
