# Edge exchanges throughout a vertex layout of a smallest five-flow obstruction

Two vertex-disjoint edges will be called **exchangeable** if both alternate pairings of their four ends give graphs with nowhere-zero five-flows. Suppose a cubic bridgeless five-flow counterexample exists, and let n be the minimum order. There is one such graph G with a vertex ordering for which the following statements hold simultaneously.

* On every prefix cut, any even, nonempty set of crossing edges may be paired arbitrarily inside the two respective shores. Every bridgeless graph obtained in this way has a five-flow.
* Every matching on any one prefix cut has all its pairs exchangeable. For any three members, the double cover shifting just those three edges has a five-flow.
* If r is the largest size of a matching in G with all its pairs exchangeable, then the cutwidth of the ordering is at most $`3r`$. In particular n is bounded by the explicit function of r given below.

## A simultaneous minimum for compatible cuts

Label the n vertices and fix any laminar family of subsets, meaning that any two are nested or disjoint. Minimize the sum of their cut sizes over all labeled bridgeless cubic counterexamples of order n. A minimum exists. One may first minimize the maximum of the family cut sizes and then break ties by their sum.

Choose a member A. Remove a nonempty even set S of crossing edges. They give one list of ends in A and one outside. Pair the entries in each list arbitrarily and insert the corresponding edges. Multiple ports at a vertex are permitted. At A the cut size decreases by $`|S|`$. At every other member B the cut size weakly decreases. Indeed, one side of the B cut lies entirely on one side of A. Every selected end on that side of B previously belonged to an edge crossing B. Every new edge crossing B uses one of those ends and no two new edges use the same end. Unselected edges retain their contributions.

Consequently the new graph cannot be a connected bridgeless counterexample of the same order. If it is bridgeless and disconnected, each component is smaller and admits a five-flow, which gives one on their union. This proves the reconnection statement for all cuts of the one family. Prefixes of a fixed vertex order form such a family. For a tree whose leaves are the labeled vertices, orient its edge cuts away from a root. Those cuts also form a laminar family, so the same conclusion holds throughout any prescribed tree layout, for its corresponding extremal graph.

For a pair of vertex-disjoint crossing edges, deletion leaves a connected bridgeless graph. Disconnection would require an original cut of size at most two. A surviving bridge would give an original cut of size three containing both deleted edges. Every three-cut of an order-minimal counterexample is a vertex star, and disjoint edges do not share a star. Both alternate reconnections are therefore bridgeless. The inward one has a five-flow by the extremal argument. Opening the two edges in the original graph gives a four-port response that vanishes on the original pairing. A positive alternate contraction forces the full response to be a positive multiple of the difference of two partition indicators. In particular both alternate reconnections have flows and the double cover shifting these two edges does too. Applying the three-edge theorem proves the matching-triple assertion. [Two opened edges in an arbitrary position](EDGE-EXCHANGES-ON-SHORT-BONDS-AND-AT-ZERO-BOUNDARIES.md). [Pair covers](TWO-LABEL-EXCHANGES-AT-A-MINIMUM-CYCLIC-CUT.md#five-flows-on-cyclic-covers-with-two-shifted-edges). [Triple covers](FIVE-FLOWS-ON-THREE-EDGE-DOUBLE-COVERS.md).

In the vertex order, associate each edge to the interval of prefix indices it crosses. Two vertex-disjoint edges that fail to be exchangeable must have disjoint intervals. This holds in the same graph and order for every such pair, regardless of their distance or the connectivity of the prefix.

## From an exchangeable matching to a finite order bound

Use the prefix family and its chosen counterexample. A cut of width k has a bipartite graph of crossing edges with maximum degree at most three. Its edges can be partitioned into three matchings. For example, pad its two vertex classes to equal sizes and add edges between deficient vertices until the bipartite multigraph is three-regular. Hall's theorem gives a perfect matching, and removing successive perfect matchings gives the desired edge coloring on restriction. Hence one matching has at least $`\lceil k/3\rceil`$ edges. Since all its pairs are exchangeable, every prefix cut has width at most $`3r`$.

The [two-group finite-state argument](TENSOR-SECTIONS.md#two-flow-groups-give-finite-cores-at-bounded-cutwidth) now applies to the original graph. For an explicit bound one can use a single bridgelessness witness. Fix a nowhere-zero flow modulo six on G, which exists by Seymour's theorem. At every prefix of arity j, record its full mod-five boundary support and the **one ordered tuple** of outgoing currents induced by this fixed six-flow. Label the ports deterministically and use the same outward convention at every prefix. If two ordered states coincide, replace the larger prefix by a copy of the smaller and reconnect equally labeled ports. The five-flow support is identical, while the recorded six-flow on the prefix glues to the fixed six-flow on the exterior. Every component of the replacement is therefore bridgeless. At least one component still has no five-flow, contradicting minimum order. This argument allows parallel edges.

Let $`b_0=u_0=1`$, and for $`j\ge1`$ put
```math
 b_j=\frac{4^j+4(-1)^j}{20},\qquad u_j=\frac{5^j+5(-1)^j}{6}.
```
There are $`b_j`$ orbits of nonzero-entry balanced mod-five tuples under common scaling, and $`u_j`$ balanced nonzero-entry tuples modulo six. Indeed the number of balanced nonzero-entry tuples over a cyclic group of order q is $`((q-1)^j+(q-1)(-1)^j)/q`$ by summing its additive characters. Common nonzero scaling over the field of five elements is free when j is positive. Thus there are at most $`u_j2^{b_j}`$ states at arity j. The $`n+1`$ prefixes, including the empty and full ones, must all have different states, giving
```math
               n\le \sum_{j=0}^{3r} u_j\,2^{b_j}-1 .
```

Equivalently, if the smallest counterexample exceeds the displayed bound with a proposed integer R in place of r, its selected layout contains a cut with a matching of more than R mutually exchangeable edges. Indeed otherwise every cut has width at most $`3R`$ and the same state count applies. This gives an explicit finite-core reduction conditional on a uniform bound for those matchings. Their size in arbitrary smallest counterexamples remains open.
