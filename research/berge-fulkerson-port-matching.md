# Berge–Fulkerson: finding a repair with alternative rectangle ports

**Scope:** exact optimization of parity-switch forests in a supplied rectangle system. This is a sufficient certificate for the full cubic statement, not a universal existence theorem. Direct written self-audit only; no independent review, formal verification, or priority claim.

Use the four supplied disjoint matchings of the doubled graph and their residual 2-factor R from the [switch-forest proof](berge-fulkerson-parity-switch-forests.md). A port is a particular copy of a residual edge. Allow a list of candidate rectangles joining different residual cycles. Each rectangle uses two ports and two edge copies of one fixed perfect-matching color. Several candidate rectangles may share a port; at most one can be selected.

Assume that a colored edge copy has a well-defined port at each endpoint among the candidate rectangles using it. In other words, all candidates that use that copy at a given endpoint pair it with the same residual edge copy there. This condition holds in particular if distinct available ports on any residual cycle are vertex-disjoint. The general condition allows overlapping ports if their candidate colored copies do not conflict. A collection of candidates with pairwise distinct ports is then copy-disjoint: reuse of a colored copy would require reuse of its port at the endpoint.

## A perfect matching formulation

Make an auxiliary graph with one vertex for each port. Its external edges are the candidate rectangles, joining their two port vertices; give each such edge the rectangle's nonnegative cost. The vertices are grouped by original residual cycle. A group's demand is one if that cycle is odd and zero otherwise.

For a group containing m ports with demand p, add one dummy vertex if the parity of m is different from p. Put all zero-cost edges of a clique within each augmented group. Dummies have no external edges. Solve minimum-weight perfect matching in this auxiliary graph, or report that none exists.

If a perfect matching exists, its external edges give a collection of rectangles with distinct ports. For each group the number of incident external matching edges has the parity of the augmented group size, namely its demand: every internal matching edge uses two group vertices. Conversely, every collection of distinct-port rectangles with these parities extends to an auxiliary perfect matching. The unmatched vertices in each augmented group number an even amount, and the internal clique pairs them at zero cost. This establishes exact equivalence and cost accounting at the matching stage.

## Extract a minimum-cost repair forest

Project the selected rectangles to edges between the original residual cycles, keeping parallel edges where they occur. The odd-degree vertices of the resulting multigraph are exactly the odd residual cycles. Delete graph cycles (including a parallel two-cycle) until it is a forest. This preserves the parities and cannot increase cost. Each connected component of the forest contains an even number of odd-degree vertices and therefore an even number of odd residual cycles. Chosen rectangles remain copy-disjoint, so the switch-forest criterion completes all six matchings. The incidence graph of these rectangles is just the subdivision of this forest.

Conversely, any distinct-port rectangle forest whose components contain an even number of odd residual cycles has an edge subset with the prescribed parities. In each tree include a bridge exactly when the number of odd residual cycles on one side is odd; parity of the whole tree makes the side choice irrelevant. At a vertex, the branch sides partition all other vertices of its tree, so its resulting degree has the desired parity. Removing unneeded edges does not increase cost and preserves port compatibility. Thus its cost is at least the auxiliary perfect matching optimum, while the forward direction attains no more than that optimum. This proves the minimum-cost claim over all compatible rectangle forests in the supplied system. In particular, infeasibility means no such forest exists in this system, not that G lacks a Berge–Fulkerson cover.

This differs from the T-join corollary for a globally copy-disjoint list: the auxiliary perfect matching enforces capacity one on a port shared by alternative rectangles. The port ownership hypothesis is needed to infer colored-copy disjointness; without it a port matching may still select two rectangles which conflict on a colored edge.

## Audit and attribution

The imported algorithmic ingredient is ordinary minimum-weight perfect matching, in the tradition of [Edmonds' matching-polytope theorem](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf). The underlying unresolved conjecture is [Fulkerson's](https://doi.org/10.1007/BF01584085); recent partial results include [Luo et al.](https://doi.org/10.1002/jgt.70097). The gadget is separately checked when there are no ports in a cycle, when there are parallel candidates, and when nonnegative costs permit deleting quotient cycles. This is a new deduction in the present notes, not a claim of literature priority.
