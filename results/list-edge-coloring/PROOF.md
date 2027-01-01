# List Edge-Coloring Conjecture: balanced kernel-orientation barrier

**Scope.** The original written self-audit concerns certificates for the kernel method. The [partial Lean formalization](FORMALIZATION.md) checks the necessary conditions for a kernel-perfect orientation within the stated outdegree budget. The absence of such an orientation does not decide list edge-colourability. No independent mathematical review or priority claim.

## Exact regular case

Let G be a finite simple k-regular graph. Its line graph has a kernel-perfect orientation with maximum outdegree at most k−1 **if and only if G is bipartite**. Thus on a nonbipartite k-regular graph that has an ordinary k-edge-colouring, a certificate by this orientation criterion cannot establish k-list-edge-colourability. The result permits arbitrary orientations, rather than a prescribed common colour order.

A kernel is an independent vertex set reached by an arc from every outside vertex. Kernel-perfect means that each induced digraph has a kernel. Each line-graph vertex represents an edge uv of G. The orientation restricted to the star at v is a tournament. Kernel-perfection forbids its directed triangles, so it is transitive. Let r_v(uv) be the number of outgoing star arcs of uv at v. Around v these ranks are exactly 0 through k−1. Because G is simple, an adjacent pair in its line graph shares only one endpoint and the outdegree of uv equals r_u(uv)+r_v(uv).

The line graph is (2k−2)-regular. All its outdegrees are therefore k−1 if none exceeds k−1, since their sum counts each line-graph edge once. Even if one allows opposite arcs for a line-graph adjacency, the same arc count forces that none was doubled. For each original edge, center both ranks by subtracting (k−1)/2; the centered values are opposite. Direct that edge from the negative end to the positive one, using both arcs if both ranks are zero. The auxiliary digraph is balanced at every vertex, because its local ranks are symmetric about zero. Each weak component is strongly connected: a source in the condensation has no incoming arcs, and balance makes its outgoing cut empty too.

A strongly connected digraph whose underlying graph is not bipartite has a directed odd cycle. Otherwise all closed directed walks are even, since a closed walk splits into directed cycles. For any vertex, all directed paths from a fixed root to it have the same parity, as can be checked by appending a return path. Parity then gives a bipartition. A directed odd cycle in the auxiliary digraph uses, at every vertex, an incoming edge of nonnegative centered rank and an outgoing edge of nonpositive centered rank. The two ranks cannot both be zero since a star has only one zero. In the line orientation the incoming edge has strictly higher outgoing rank and hence points to the outgoing edge: in a transitive tournament, arcs point from larger outgoing degree to smaller. Consequently the edges of the cycle give a directed odd cycle in the line graph, with no chord because the underlying simple cycle's nonconsecutive edges are disjoint. The induced directed odd cycle has no kernel: selected and unselected vertices would have to alternate. This contradiction proves bipartiteness. Conversely, for a bipartite k-regular graph, take a k-edge-colouring and reverse the colour preference order on one side. Galvin's kernel orientation meets the bound.

## Irregular half-degree budgets

For any finite simple G, an orientation satisfying the stronger local budget d^+(uv)≤(d(u)+d(v)−2)/2 for every original edge again has equality everywhere by the outdegree sum. If the orientation is kernel-perfect, center each rank r_v(e) at (d(v)−1)/2. The two centered ranks on an edge sum to zero. The same balanced-digraph argument proves G bipartite, and equality implies the endpoint degrees have identical parity along every edge.

There is an exact structural characterization of the existence of such a kernel-perfect orientation. In addition to bipartiteness and constant degree parity in each component, the edges of each component must partition into the following factors. For every positive centered rank magnitude t that occurs, use a 2-factor on the vertices whose rank intervals contain t; equivalently their degrees are at least 2t+1. In an odd-degree component there must also be one perfect matching for the zero ranks. To see necessity, the edges of magnitude t form a factor with one incoming and one outgoing edge at every vertex that supports it, and zero-rank edges meet each odd-degree vertex once. For sufficiency, direct the cycles of each factor. Give its tails rank −t and its heads +t after centering, and give the additional matching zero. These are all ranks exactly once per vertex. Orient each star toward smaller outgoing rank. For any edge-induced subgraph of the original bipartite graph, stable marriage for its restricted preferences supplies a kernel as in Galvin's proof. Thus the induced line subdigraphs are kernel-perfect, and the half-degree budget is exact. This local half-budget condition is stronger than ordinary list-edge-colourability.

## Quantitative defect alternative

Suppose G is connected, simple and k-regular, with edge-connectivity λ. Take any ordinary kernel-perfect orientation of its line graph, now allowing outdegrees above k−1. Call an edge bad when its line outdegree is not k−1, and let B be the set of these edges. Delete the bad edges from the original graph and apply the centered-rank auxiliary orientation to the good edges as above. Every strong component is bipartite, because a directed odd cycle would still give the same kernel obstruction. If there is one strong component, G−B is therefore bipartite.

Otherwise take a nonempty proper source component with vertex set S. A good crossing edge contributes one outgoing auxiliary arc; no good crossing edge can be bidirected because the source has no incoming arcs. The excess outgoing auxiliary arcs across the cut are bounded by the number of bad incidences in S: before dropping bad incidences, each vertex had equally many positive and negative ranks. A bad internal edge contributes at most two to this bound and a bad crossing edge at most one. Adding the bad crossing edges to the good cut count proves |δ_G(S)|≤2|B|. Thus either deleting the bad edges makes G bipartite, or |B|≥λ/2.

Let s be the sum of positive excess outdegrees above k−1, and let τ be the minimum number of edges whose deletion makes G bipartite. Since the total signed excess is zero, the absolute excess sums to 2s and |B|≤2s. The preceding alternative gives s≥min(τ/2, λ/4). This is a bound on the slack required by this specific certificate method, not a lower bound on the list chromatic index.

## Sharpened slack by keeping edges with unequal balanced signs

The auxiliary digraph need not discard every edge whose two centered ranks fail to sum to zero. Keep every edge whose endpoint signs are opposite, directed from the negative end to the positive end, and every edge with one zero and one nonzero sign, directing it so that the head is nonnegative and the tail nonpositive. Two zero ranks give both arcs. Delete only the edges with two strictly positive signs or two strictly negative signs. Call these sets P and M. Every strong component of the remaining digraph is bipartite by the same odd-cycle argument, since the two incidences at a vertex along a simple directed cycle cannot both be its sole zero rank.

Take a proper source component S if there is more than one strong component. At each original vertex the sign sum is zero. A deleted P edge contributes one at each incidence to the new divergence, and a deleted M edge contributes minus one at each incidence. A kept edge with distinct signs and one zero changes the neutral endpoint's contribution from zero to +1 if the other end is positive and to −1 if the other end is negative. Thus the number of good outgoing arcs of the source cut equals this summed divergence. Adding the deleted crossing edges cancels the contribution of crossing M edges and makes the contribution of each P edge that touches S at most two. It follows that the full cut has size at most 2|P| plus the number of zero/positive edges, with no zero term when k is even.

For even k, centered ranks are half-integers and every edge of P contributes at least one to the positive excess s. Hence the source cut costs at most 2s. The total absolute excess is 2s, and each deleted edge has absolute excess at least one, so at most 2s edges are deleted. If the auxiliary digraph is strongly connected, these deletions make G bipartite. Combining the cases gives

```math
s\ge \frac{1}{2}\min(\lambda,\tau)
\quad\text{when k is even}.
```

For odd k, nonzero ranks are integers. Every P edge contributes at least two to s, and every zero/positive edge contributes at least one. So the source cut costs at most s. Every deleted edge has absolute excess at least two, so at most s are deleted. In this case the conclusion strengthens to

```math
s\ge \min(\lambda,\tau)
\quad\text{when k is odd}.
```

This refinement still concerns an ordinary kernel-perfect orientation of the simple line graph, not a bound on list edge colours. In particular it counts global slack, not individual list sizes.

## Prior art and audit

[Galvin's original proof](https://kostochk.web.illinois.edu/math581/galvin.pdf) supplies the bipartite orientation and the stable marriage interpretation. [Borodin, Kostochka and Woodall](https://doi.org/10.1016/S0012-365X(98)00091-0) characterize kernel-perfect line orientations by clique kernels and chords or pseudochords of directed odd cycles. [McDonald, arXiv:1508.01820](https://arxiv.org/abs/1508.01820), studies orientations given by a vertex partition and an ordinary edge-colouring, and already exhibits failures on particular classes. The argument here concerns arbitrary line-graph orientations at the exact balanced budget and gives a quantitative defect alternative. Current research includes class-specific advances, for example [arXiv:2608.22895v2](https://arxiv.org/abs/2608.22895v2), and [Bonamy, Delcourt, Lang and Postle](https://arxiv.org/abs/2007.14944) treat local list sizes. A targeted search identified no exact earlier statement of the rank-centered barrier, but priority is uncertain.

The direct audit checked the degree sums, local transitivity, symmetry of ranks, source-cut inequality, the absence of chords in every simple cycle's selected line vertices, and the distinction between kernel certificates and list colourability.

A supplemental direct enumeration checked all 94,640 local-order profiles of the 5-cycle, K4, K3,3 and the triangular prism, by testing kernel existence in every induced line subdigraph. Exactly 30 profiles met the balanced budget; the 12 on K3,3 were kernel-perfect, and none of the 18 on the nonbipartite graphs were. The quantitative bound held on every kernel-perfect profile in the sample. The finite enumeration supplements the proof and is not independent mathematical review.

[Immutable research proof and audit](https://github.com/1337isnot1337/solved-conjectures/blob/8db509c8142a080409e876254f18f47f1abc91e2/research/list-edge-coloring-balanced-kernel-barrier.md), blob `63748ee07e05c8bcdd6942a8239310fcf2d1c85b`.
