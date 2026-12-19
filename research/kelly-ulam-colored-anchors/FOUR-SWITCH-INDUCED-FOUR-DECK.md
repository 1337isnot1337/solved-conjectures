# Kelly–Ulam: exact induced four-deck change under a four-vertex switch

**2026-12-15.** A restricted extension of the [clique-count test](FOUR-SWITCH-CLIQUE-TEST.md). The conjecture remains open. Direct written proof and self-audit only; no independent review, formal verification or priority claim.

## Exact criterion

Let G and G' be related by Godsil–McKay switching on a regular four-set B, so exterior vertices meet B in zero, two or four vertices. Use the product-positive sign-triple coordinates of the [clique-count test](FOUR-SWITCH-CLIQUE-TEST.md). A half-neighbor has a type i in {1,2,3} and a sign s if it sees the two B vertices whose i-th coordinate is s.

For e=0,1,2,3, let T_e be the signed count of exterior triples consisting of exactly one half-neighbor of every type and inducing exactly e edges. The sign is the product of the three half-neighbor signs, and each unordered triple contributes once. Write ΔF for the ordinary induced count of a four-vertex graph F in G minus that in G'. The four-decks coincide if and only if all T_e vanish. Explicitly:

| F | ΔF |
| --- | --- |
| K4 | T_3 |
| diamond (K4 minus an edge) | T_2 - 3 T_3 |
| paw (triangle with one pendant edge) | T_1 - 2 T_2 + 3 T_3 |
| claw (three-leaf star) | T_0 + T_2 |

The four measurements recover all four signed counts by back substitution and hence give all the information about this switch contained in ordinary induced four-vertex counts. For parents of order at least five these counts are determined by the ordinary vertex-deleted deck: sum over cards and divide by n-4.

## Proof

In the sign-triple coordinates, multiplying by any product-positive sign triple permutes B and is either the identity or one of the three double transpositions. Every such permutation preserves G[B]: opposite pairs have equal induced edge indicator, by summing the B-degrees on each complementary pair and subtracting the shared crossing-edge count. For any exterior set Y using at most two types of half-neighbors, choose a translation negating the represented coordinates and preserving product +1, using an unrepresented coordinate to fix parity. It identifies the switched and unswitched graphs on B union Y, fixing Y pointwise. Zero and full neighbors impose no restriction. It follows, by counting four-subsets within each bucket with exact exterior part Y, that buckets with one or two exterior vertices contribute no difference. Buckets entirely inside or entirely outside B are unchanged. The only buckets still to consider have one vertex in B and three exterior vertices using the three distinct half-neighbor types.

Fix such a triple Y and call E its exterior graph. For any subset M of Y, prescribe that the single B vertex be adjacent to exactly M. The required sign for its coordinates is the sign of the corresponding exterior vertex for members of M, and its negative otherwise. There is one B vertex with this mask if the prescribed product is positive and none otherwise. Switching reverses the product of all three required signs. Consequently the difference for this specific mask is

    (product of the signs of Y) times (-1)^(3 - |M|).

Sum over masks that produce F on E plus the additional vertex. For E with e edges, E is determined up to isomorphism, and this sum is independent of which types occur at which vertices: mask weights depend only on |M|. This proves that every four-vertex induced discrepancy is a linear combination of the T_e. For an audit of the displayed formulas, the four full coefficient vectors, interpreted as signed sums of graph types, are:

| e | Graphs and coefficients, grouped in increasing mask size |
| --- | --- |
| 0 | empty −1; single-edge +3; wedge-plus-isolate −3; claw +1 |
| 1 | single-edge −1; wedge-plus-isolate +2 and 2K2 +1; triangle-plus-isolate −1 and P4 −2; paw +1 |
| 2 | wedge-plus-isolate −1; claw +1 and P4 +2; C4 −1 and paw −2; diamond +1 |
| 3 | triangle-plus-isolate −1; paw +3; diamond −3; K4 +1 |

Every row uses all eight masks, with total coefficient zero. The displayed four measurements give a triangular system, so their simultaneous vanishing forces every T_e to vanish; the converse follows from the mask formula. As a cross-check, the ordinary noninduced claw difference is T_0+T_1+T_2+T_3: it is induced claw plus paw plus twice diamond plus four times K4. This equals the product of the three marginal type imbalances, in agreement with counting stars by degrees and the [cubic degree test](FOUR-SWITCH-DEGREE-TEST.md).

## Nine-vertex witness missed by every clique count

Take B=K4 and the same five exterior vertices as in the [fixed-card clique example](FOUR-SWITCH-CLIQUE-TEST.md): a± of type 1, b± of type 2, and z of positive type 3. Change the exterior edges to exactly a+b+, a−b− and za+. The exterior graph is a three-vertex path plus an edge. The unique exterior triple with two edges is {z,a+,b+}, so T_2=1 and T_3=0. The signed T_0 and T_1 are respectively −1 and 0: the other eligible triples are {z,a−,b+}, {z,a+,b−}, {z,a−,b−}, with weights −, −, + and zero, one, one edges. Thus Δdiamond=1. All clique counts agree by the exact clique formula: the exterior has no triangles or larger cliques, and fewer than three exterior vertices cannot see three types. Degrees still agree: each B vertex sees two of the four balanced vertices and has either zero or one extra neighbor z, while exterior degrees are unchanged. The card deleting z still matches via the simultaneous swaps a+ ↔ a− and b+ ↔ b−. The same regular orthogonal conjugation proves equality of adjacency and complement spectra. Thus a proper ordinary induced count distinguishes two fixed-card completions even though all ordinary clique counts, degrees and both spectra agree. This is not a full-deck collision, nor a claim of simple hidden spectrum.

## Eleven-vertex witness: identical four-decks, different five-decks

Keep B=K4 and a±, b±, z with their previous types and signs. Introduce exterior vertices u+, u− both adjacent to all four members of B. Replace all exterior edges by

    u+a+, u+b+, u+z, u−a−, u−b−.

The exterior is a disjoint claw and three-vertex path. The half-neighbors are independent in the exterior, so T_1=T_2=T_3=0 and T_0=(1-1)(1-1)(1)=0. The ordinary four-decks therefore agree, as do all ordinary clique counts by the clique formula (the exterior is triangle-free). The degree multisets still match; the two full neighbors add two uniformly to B degrees. The card deleting z still matches, now exchanging both sign pairs and the two full vertices. Regular orthogonal conjugation still gives matched adjacency and complement spectra.

Let F be the cone over the claw, equivalently two adjacent vertices each joined to the same three otherwise independent vertices. It has five vertices and seven edges. The ordinary induced F count in G minus G' is precisely one. To see this, partition five-subsets by exact exterior part Y. As before, buckets with at most two half-neighbor types give no difference by a translation of B; buckets using only exterior vertices also agree. Any remaining bucket meets all three types and at least one vertex of B, leaving just two cases:

1. **Three exterior vertices, two in B.** The exterior triple is independent. The two B vertices share their sign in just one coordinate, since distinct product-positive triples differ in exactly two signs. Hence at most one of the three exterior vertices can be adjacent to both B vertices, and the other two contribute at most one crossing edge each. Including the edge within B gives at most five edges, not seven.
2. **Four exterior vertices, one in B.** With four half-neighbors, crossing edges number at most four and there are no exterior edges. With a full vertex and three half-neighbors, reaching seven edges requires all four crossings and all three possible exterior edges. The only four-set that qualifies on exterior edges is {u+,a+,b+,z}. In G it has exactly one common B neighbor (the product-positive +++ point). In G' its three half-neighbor signs prescribe −−− and there is none. The one occurrence in G has the shape F.

This counts the entire discrepancy, not just a colored or labeled occurrence. Since five is a proper order, the full vertex-deleted deck separates the two completions. The example advances the restricted obstruction by one order: degree, spectral, complete clique, and induced four-vertex data together still leave a false candidate.

## Sources and next question

The underlying switching is [Godsil and McKay (1982), §2](https://cs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf); the ordinary proper-subgraph count is Kelly's double count. See [Groenland, Johnston, Scott and Tan, Reconstruction from smaller cards](https://doi.org/10.1007/s11856-025-2858-3) for the modern deck setting. A focused check for switching and induced four-vertex count formulas did not establish priority. The proof audited the possibility that collisions of unlabeled masks erase information: the four explicit counts recover T exactly despite those collisions. Next: classify which vanishing cases are exposed by proper five-vertex motifs and whether the same fixed-card obstruction can persist through any prescribed motif order.
