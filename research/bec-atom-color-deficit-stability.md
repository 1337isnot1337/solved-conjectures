# Tight BEC atoms with insufficient pair compression contain near-full cliques

**Scope:** Structural reduction for the [tight-atom exact BEC theorem](bec-tight-neighborhood-atoms.md). It replaces local pair-grouping hypotheses by the exclusion of large actual cliques, apart from isolated full cliques which can be booked separately. Direct written self-audit, no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

Let P be an atom of tight vertices, with small fixed parameters δ,ε as in the atom theorem. Take a maximum matching M in the complement of F[P], let l=|M|, and write Q for its unmatched vertices. Q is a clique in F. Pairing along M and leaving all of Q singleton gives c=|P|−l groups. Since a two-element independent group is a complement edge, c is the minimum number of groups among partitions using only singletons and pairs.

## Capacity bounds the shortfall

Suppose |Q|=m≥4b/5. Put t=b−m (it can be −1), and η=2δ+16ε. For w∈P minus Q choose any q∈Q. Their closed neighborhoods intersect in at least (1−η)b+1 vertices by the atom lemma. Since N_F[q] contains Q and has size at most b+1, at most b+1−m members of that intersection lie outside Q. Thus every w outside Q in P has at least m−ηb neighbors in Q. The m clique vertices have total edge capacity at most m(b−m+1)=m(t+1) into the complement of Q. Counting only the 2l matched vertices gives

~~~math
2l(m-\eta b)\le m(t+1) .
~~~

For small enough δ,ε this implies l≤3(t+1)/5. In particular, for the color deficit g=b+1−c=t+1−l we have

~~~math
g\ge 2(t+1)/5, \qquad
m\ge b+1-5g/2, \qquad
|P\setminus Q|=2l\le3g.
~~~

The external degree of Q, including neighbors outside P, sums to at most m(t+1). Thus when g is small, the obstruction to pairing down to fewer colors is an actual nearly full clique with a small total attachment budget, not just a large abstract chromatic number.

The endpoint cases sharpen without any asymptotic notation. If g=0 then t=−1 and l=0, so P=Q=K_(b+1), an isolated component by degree saturation. If g=1 then t≤1. This means either t=0,l=0 and P=K_b, or t=1,l=1 and P has order b+1 with complement matching number exactly one. In the latter case the nonempty complement consists of a star or a triangle plus isolated vertices: its edges are pairwise intersecting, and two intersecting edges can be met by a further edge avoiding their common vertex only by closing their triangle.

An additional useful local fact is that, for each pair {u,v} in M, either one endpoint is complete to Q in F, or both endpoints have precisely the same unique nonneighbor in Q. Indeed, if their sets of nonneighbors in Q are both nonempty and permit different choices q,q', replace the edge uv of M by uq and vq' in the complement, contradicting maximal size. The capacity argument above uses both endpoints' aggregate degrees and does not need to assume the same-hole alternative is absent.

## Consequence for the grouping hypothesis

Fix small ν>0 and k=⌊(1−ν)b⌋. For δ,ε sufficiently small, an atom failing the k-group condition with groups of size at most two has c>k. The atom order bound |P|≤(1+O(δ+ε))b gives m=2c−|P|≥4b/5 for small ν,δ,ε. The preceding estimate now gives m≥b+1−(5/2)(b−k)≥(1−3ν)b for large b. Consequently, if the tight exception has no clique of size at least (1−3ν)b except for isolated K_(b+1) components, no other atom fails the grouping condition.

The isolated full cliques can be prepacked first on disjoint equitable independent source classes, as in the [frugal reservoir argument](bec-frugal-exception-reservoirs.md). There are o(a) such components since the tight set has order o(γ²n). They use o(n) source labels, have no outside target edges, and their contribution to the final weighted source rows is zero. For a hypothetical nonpacking sequence the remaining near-clique reservoirs still number (1−o(1))b after these deletions: discard any newly depleted parts, charging them to the o(n) booked labels. The retained reservoirs suffice for a fixed color deficit and an unused reserve. The closure spill of the rest is unchanged, because the isolated clique components had no connections to it.

Thus, in the upper-cut regime, the large-clique exclusion above and either the [low-backward-degree](bec-tight-neighborhood-atoms.md) or [bounded-chromatic](bec-colored-atom-spill.md) spill condition imply exact packing against arbitrary capped H, with no supplied group partitions. The remaining hard atom type contains a nonisolated almost full clique. For example, an almost full clique with sparse external links is not treated merely because its total attachment budget is small.

**Audit and attribution.** All capacity counts concern original target degrees, not degrees after peeling. Q is the unmatched set of a maximum complement matching; a maximal matching gives a clique Q but is insufficient for the endpoint replacement assertion. The completion is inherited from the cited atom and weighted-transfer proofs and [Kim–Liu](https://arxiv.org/html/2612.10346v1). No new claim about the unrestricted conjecture or priority is made.
