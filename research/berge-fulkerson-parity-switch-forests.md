# Berge–Fulkerson: parity repair by alternating switch forests

**Scope:** a constructive sufficient criterion, not a proof of unrestricted Berge–Fulkerson. Direct written self-audit only. No independent review, formal proof, or priority claim.

## Setup

For a finite loopless cubic graph G, double every edge, keeping the two copies distinguishable. Six edge-disjoint perfect matchings of the doubled graph are equivalent to a Berge–Fulkerson cover of G: project them back to original edges, or assign the two occurrences of each original edge to its two copies.

Suppose four edge-disjoint perfect matchings P1 through P4 of the doubled graph are supplied. Their complement R is a spanning 2-factor. The task under this hypothesis is to exchange some edges with those matchings so that every residual cycle is even, at which point alternating around the cycles gives the final two matchings.

A switch is a simple alternating circuit in R and one P-color, using one R-edge from each of at least two distinct cycles of R. Its P-edges connect the endpoints of those R-edges cyclically. Distinct switches need not be vertex-disjoint. Require only that they do not share any R-edge copy, or any colored P-edge copy. Define their incidence graph to have one part consisting of original residual cycles and the other part consisting of the chosen switches, with incidences for cycles used by a switch.

## Forest criterion

If the incidence graph is a forest and each of its connected components contains an even number of odd original residual cycles, then G has a Berge–Fulkerson cover.

Process the switches in any order. The chosen circuit is still alternating in its P-color and the current residue: each required original copy has not been used by an earlier switch, and switching adds only the copies being exchanged. If switches share a vertex but use distinct P-colors, each remains valid because a switch changes the incidences of its own color only. If they have the same color, they cannot share a vertex: that color's original matching had only one copy incident there, and the hypothesis forbids reuse of it.

Inductively, the connected components of the incidence graph of the switches processed so far correspond to single current residual cycles, each using the union of the original vertex sets in that component. A new switch meets distinct such components. Otherwise a path in the processed incidence forest between two of its original cycles, together with the new switch, would create a cycle in the prescribed forest. At each of those current cycles, deleting its selected R-edge leaves one path between the endpoints (this includes original cycles of length two). The new P-edges concatenate these paths to one cycle, because they followed the switch circuit. Replacing those P-edges in the matching by the removed R-edges preserves exactly one edge of that P-color at every involved vertex. The inductive claim follows.

Finally, the length of each new residual cycle is the sum of the lengths of the original cycles in its incidence component. This is even by hypothesis. Taking alternate edges on every even residual cycle gives two perfect matchings of the doubled graph, alongside the four switched matchings.

## Rectangle case and minimum-cost repair

Call a switch on two residual cycles a rectangle. Suppose a family of available rectangle certificates is supplied and all of them satisfy the same copy-disjointness condition globally. Form a multigraph Q on the original residual cycles, with an edge per available rectangle, and mark the odd residual cycles. If each connected component of Q has even marked parity, any spanning forest suffices for the theorem. This includes routes which pair odd cycles indirectly through even cycles.

There is a polynomial method to find a minimum-cost subfamily satisfying the forest-and-parity certificate within this fixed collection, for nonnegative costs. It is a minimum-cost T-join in Q with T the set of marked vertices, where a T-join is an edge set whose odd-degree vertices are exactly T. Its connected components automatically have even marked parity and any cycles can be removed without increasing cost. Conversely, inside each tree of a feasible forest, an even set of vertices has a T-join contained in the tree: include an edge exactly when one side of its deletion has odd marked parity. Thus the two minimization costs agree. Minimum-cost T-joins reduce to shortest paths between the marked vertices and minimum-weight perfect matching. The theorem does not assert that a globally copy-disjoint collection of rectangles exists in an arbitrary cubic graph.

For a strict illustration beyond directly pairing odd cycles, use two triangles A and B and a six-cycle C. Join the three vertices of A by matching edges to three consecutive vertices of C, and similarly join B to the other three. The graph is bridgeless and is 3-edge-colorable: color the six-cycle periodically with three colors, give each spoke the missing color at its endpoint on C, then finish each triangle using the three distinct spoke colors of its vertices. In the doubled graph take one copy of this three-coloring and take the second copies of the spokes as P4. The residue is the second copy of each of A, B, C. A rectangle can join A to C and a copy-disjoint rectangle can join B to C, using adjacent endpoints in the respective consecutive groups. They form a tree with two odd cycles. There is no original edge joining A to B, hence no direct rectangle between them. This is an example of the certificate's extra flexibility, not a new claim of Fulkerson colorability for that example.

## Prior art and audit

The original six-matching problem is attributed to [Fulkerson](https://doi.org/10.1007/BF01584043) and [Seymour](https://doi.org/10.1112/plms/s3-38.3.423). [Magalhães Júnior–Silva](https://arxiv.org/abs/2607.29511) restate the cubic conjecture; their infinite variants are not this criterion. [Luo et al.](https://doi.org/10.1002/jgt.70097) develop partial matching covers and use alternating circuits for permutation graphs. [Disjoint odd circuits can be quelled](https://www.sciencedirect.com/science/article/pii/S0095895622001241) is a different perfect-matching construction. [Oum's exposition](https://arxiv.org/abs/2607.16356) distinguishes the cycle-double-cover theorem from stronger prescribed layer counts. Alternating exchanges and the T-join algorithm are classical. The exact copy-disjoint incidence-forest criterion was not located in a bounded search; no priority is asserted.

The direct audit checked parallel copies, preservation of every matching at shared vertices, the forest induction rather than a possibly invalid simultaneous cycle merge, the even-parity completion, and both directions of the minimum-cost reduction. The unrestricted conjecture does not follow without an existence theorem for the starting matchings and suitable switches.
