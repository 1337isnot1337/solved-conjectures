# Kelly–Ulam: a narrow window for the first induced separator

**2026-12-16. Restricted research result.** For the [middle-layer pairs](MIDDLE-LAYER-SELECTOR.md), ordinary induced counts first differ at order binom(t,2)+O(t). The bounds below apply to the specified all-orders choice of loads, not arbitrary graph pairs. Direct written audit; no independent review or priority claim.

Put h=t/2 and k=binom(t,2). For the constructed pair at sufficiently large n, let s be its first order of different ordinary induced counts. Then

    k+t+h ≤ s ≤ k+6t+h+1.

The support-typed obstruction occurs exactly at h+1 supports. We do not identify the exact first ordinary separator.

## 1. A shortest obstruction on supports

The states over each h-subset form a sign pair. Both exchange and complement adjacencies between two support fibers form a perfect matching. Regard them as a signed two-lift on the support graph, with matching type as the sign. Under an odd port permutation on the underlying supports, the coordinate action on signed wedges carries exchange matchings to themselves in the relabelled graph and changes each complement matching to the other one. The relative signature is therefore positive on exchanges and negative on complements.

A closed support walk with an odd number of complement edges has at least h exchange edges. To see this, track a transformed support along the walk, complementing it whenever the number of complement edges already traversed is odd. A complement edge leaves the transformed support unchanged; an exchange remains a one-element exchange. The transformed path goes from its initial support to its complement, which takes at least h exchanges. So an odd-complement cycle has length at least h+1. Equality is attained by exchanging the h elements of one support one at a time for the h outside it, and closing by a complement edge. This cycle is induced in the support graph: along the exchange path, two positions at distance j have Johnson distance j, so a possible exchange chord has distance one, and a complement chord requires distance h and occurs only at the endpoints.

In any support subset of at most h vertices, the relative signature has product +1 on each cycle. Equivalently it can be switched away by sign flips at support fibers. Explicitly choose a sign at one vertex of each component and propagate it along a spanning tree by multiplying with the relative edge signs; the positive fundamental cycle products ensure that every non-tree edge agrees as well. This gives a local lift of any odd port permutation on that support subset, retaining all port incidences, optional marker incidences and clone edges. In contrast, for the h+1-cycle a choice of one state in each support realizes all cycle edges for exactly one of the two port parities. For one parity there are two such state assignments, since following the perfect matching edges fixes all signs after one initial choice; for the other there are zero.

## 2. Lower bound for ordinary induced counts

Fix an ordinary motif F and separately fix the numbers of port leaves and marker leaves selected in an induced copy. For any family of selected core subsets defined by the number of represented supports, the total count polynomial in the port loads is invariant under even permutations. Its difference under an odd permutation is alternating, and the degree is at most the number of selected port leaves, by the binomial weights for selecting leaves. Hence the difference vanishes when fewer than k port leaves are selected. Also, for a fixed core subset missing at least two designated representatives, swapping the corresponding two loads changes nothing in its contribution: all selected leaves of those two hosts are isolated. Its signed sum over port permutations cancels, including when we additionally restrict the number of represented supports. Averaging over all such subsets shows that this class contributes zero to the parent difference.

Independently, all copies using at most h distinct supports can be paired under the odd permutation: for each exact set of represented supports, use the local lift from section 1 on those state fibers and all ports and the marker. Map the leaves to the corresponding loads; choose clone permutations sending the designated representatives and marker to their intended images. This is a bijection between copies with a given support set and copies with its permuted set, including copies with both signs from one support. Thus any surviving difference requires at least k port leaves, t−1 designated representatives, and h+1 represented supports, hence at least k+t+h vertices. This argument works directly for disconnected motifs and does not require a connected-count transfer.

## 3. Upper bound using a degree-weighted ordinary witness

In the all-orders construction choose t as in the preceding note and m by Euclidean division there. Then m≫b(t)+q as n grows: m is asymptotic to n/log₂ n whereas the core has O(n/(log₂ n)²) vertices and q<t. Thus the t designated port representatives have distinct degrees d_1,…,d_t, all strictly above b(t)−1+q for sufficiently large n. Every other vertex has one of at most five degrees: leaf degree, bare port degree, state degree, bare marker degree, and the designated marker degree with q added. Indeed the underlying even group is transitive on supports and a global sign flip acts on each sign pair, so all state vertices of the bare core have the same degree. The other unmodified types are uniform by construction. These background degrees are the same in both parents. Let P be the product of (x−d) over the distinct background degrees; it has degree at most five and is nonzero at every d_i.

Make a labeled induced pattern F with t port positions and h+1 state positions. The state positions form the shortest support cycle from section 1. Each state position joins exactly the specified h port positions in its support; there are no port-port edges. In either parent, sum over injective induced embeddings of F, assigning weight

    ∏_(i=1)^t P(deg(φ(i))) deg(φ(i))^(i−1)

on the port positions. Nonzero weight forces these positions to use exactly the t distinct designated port representatives. Each state position must be a state clone: its neighborhood into the selected representatives has exactly h members, whereas a port clone or leaf has at most one and a marker clone has all t. Its actual support is therefore prescribed by the assignment of port positions. Supports on the cycle are distinct. The cycle is induced on those supports at the quotient level, and by the two-lift analysis precisely one parity of port assignments admits the cycle. In that parity there are 2·4^(h+1) embeddings extending each assignment, from the two sign choices and clone choices. The other parity has zero.

Passing between the parents applies an odd permutation to the port degree assignments, leaving the admissible parity of port assignments in the core unchanged. Thus the difference of the weighted counts, up to sign, is

    2·4^(h+1) (∏_j P(d_j)) det [ d_j^(i−1) ]_(i,j=1)^t.

It is nonzero by the Vandermonde determinant. This proves a difference of a weighted count; the following transfer shows it is detected by ordinary induced counts of the claimed size.

## 4. Removing the weights

For a fixed finite labeled pattern, a statistic summing products of polynomial degrees at its injectively embedded vertices is a linear combination of ordinary induced counts up to the pattern order plus the total polynomial degrees. Expand into monomials. For a degree power a at an image vertex, choose an ordered a-tuple of neighbors, allowing repetitions and overlap with the original embedding. There are exactly deg^a choices. Group assignments by the equality partition of all named vertex slots and by the complete induced graph on their distinct images. For each resulting labeled graph, the number of assignments is its injective induced embedding count; the labels are determined by slots, and its embedding count is its ordinary induced copy count times its automorphism order. The number of slots bounds the induced order, and grouping has coefficients independent of the host. Thus if all ordinary counts through that order agreed, the weighted counts would agree too.

Here the original order is t+h+1 and the total degree added is at most 5t+k. Hence some ordinary induced count differs by order k+6t+h+1.

## Prior art and audit

[Ivanov](https://arxiv.org/abs/2608.11930v1) gives the prior parity-based common-card mechanism. The signed switching criterion is classical; see [Zaslavsky, Signed graphs](https://doi.org/10.1016/0166-218X(82)90033-6). The contributions here are the relative complement-cycle obstruction in this selector and the ordinary induced-count bounds. No claim is made that a labeled support-cycle witness by itself yields a difference of unweighted ordinary counts. The degree filters are essential in the stated upper bound, and their validity uses m≫b(t)+q, not an arbitrary selection of m. The entire argument is written and directly audited, not an independent or formal verification.
