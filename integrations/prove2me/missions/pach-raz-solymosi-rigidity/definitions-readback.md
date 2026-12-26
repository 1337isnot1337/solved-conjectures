# Pach–Raz–Solymosi definitions

## `Prove2MePachRazSolymosi.Plane`

This is the Euclidean space of real coordinates indexed by `Fin 2`, the ordinary real plane with its Euclidean distance and topology.

## `Prove2MePachRazSolymosi.Flexible`

Let V be any vertex type, G any simple undirected graph on V, and p any map from V to the plane. A placement p is flexible for G if **every neighborhood U of p** in the space of all placements contains a placement q satisfying both conditions below.

1. For every u and v, if u and v are adjacent in G, the distance between q(u) and q(v) equals the distance between p(u) and p(v) exactly.
2. There exist distinct vertices u and v for which the distance between q(u) and q(v) differs from that between p(u) and p(v).

The same q must meet both conditions. It may be chosen after U, and the changed pair is quantified inside this choice. That pair must be a nonedge. Either an increase or a decrease suffices. A placement differing only by a rigid motion or reflection preserves every pair distance and cannot be a witness.

Neighborhoods are for the product topology on functions V → Plane. They need not themselves be open. Equivalently one may prescribe arbitrarily small positive tolerances at any finite set of vertices and demand a qualifying q within those tolerances. For finite V this allows one common arbitrarily small tolerance at all vertices. For infinite V the definition places no simultaneous uniform closeness requirement on all coordinates.

There is no finiteness, injectivity, genericity or distinct-position assumption on p. The condition u ≠ v distinguishes vertices even if their positions coincide. There is no separate injectivity condition on q and no continuous path of placements is requested. An edgeless graph makes condition 1 automatic, but condition 2 still applies. With fewer than two vertices, or in any complete graph, no changed pair is possible, so flexibility is false.
