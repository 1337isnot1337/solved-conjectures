# Kelly–Ulam reconstruction: two-deletion incidences and a sparse ambiguity criterion

**Status:** Working research on the ordinary uncolored vertex-deck conjecture. The method below gives reconstructible information and structural sufficient conditions, including decks with repeated cards. It does not resolve the ordinary conjecture. Direct written self-audit only; no independent review, Lean verification, or priority claim.

## 1. Candidate graphs for two-deletion incidence

Index the n cards of a simple graph G by provisional labels 1 through n, keeping repeated cards as distinct copies. Choose any association of equal copies with their actual omitted vertices. No output may depend on this association except by an isomorphism of the resulting graph. Write C_i for the indexed card and d_i=|E(G)|-|E(C_i)| for the original degree of its omitted vertex: |E(G)| is obtained by summing card edge counts and dividing by n-2.

For each isomorphism type F of order n-2 seen by deleting one vertex from a card, let r_(i,F) be the number of occurrences of F obtained by one further vertex deletion from C_i. There is an unknown simple graph P_F on the card indices, in which ij belongs to P_F if deleting those two original vertices gives type F. Its degrees are exactly r_(i,F). The graphs P_F partition the edges of the complete graph on the indices. This is a partition into pair-types, not the edge set of G itself.

Any edge ij of P_F satisfies

> a(i,j;F) = d_i + d_j - |E(G)| + |E(F)| in {0,1}.

Its value identifies whether the original vertices were adjacent. Define K_F to contain pairs with positive degree demands at both ends and with this candidate value in {0,1}. Then P_F is an f-factor of K_F with its particular degree demands. This fact does not need cards to be distinct; every genuine reconstruction of the deck has some alignment of equal copies to these indexed cards and produces such a family of factors.

Additional deck-derived restrictions can safely narrow K_F. For a fixed graph B of order less than n, let t_B count its copies as induced subgraphs. The global count is obtained by the usual deck averaging. Any supported pair has

> t_B(G) - t_B(C_i) - t_B(C_j) + t_B(F)

copies of B containing both omitted vertices. This is a nonnegative integer by inclusion–exclusion. If B is a clique of order at least two and a(i,j;F)=0, the value is zero. If B is independent of order at least two and a(i,j;F)=1, it is also zero. For triangles and an adjacent pair the value is at most min(d_i-1,d_j-1). These are necessary conditions on index pairs, not an assertion that the local conditions characterize genuine two-deletion incidence.

## 2. Adjacency forced by factor support

For a fixed F, eliminate each candidate pair that is in no f-factor of K_F with demands r_(i,F). Mark as forced any pair belonging to all such factors. An edge support test fits the usual exact f-factor problem by requiring or forbidding an edge. The original P_F has not been lost. Because the original factor family partitions all index pairs, a pair supported for only one F is forced for that F, and a pair forced for one F is forbidden for every other F. Repeating these steps, retaining forced pairs as requirements in later factor tests, is sound by induction. It terminates because the sets are finite. An implementation may also stop earlier; all its surviving possibilities remain conservative. This paragraph does not assume that independently feasible factors fit together.

For each index pair retain both adjacency values still allowed by some supported F, ignoring the type difference when both types give the same adjacency value. At least one value remains. If every pair has a single value, reading those values gives a graph on the card indices isomorphic to every reconstruction of the deck. It therefore proves reconstructibility, even when some pairs have not been assigned unique subcard types. In particular, it is not necessary to resolve the full incidence partition.

If some values remain ambiguous, their pairs form a graph U on the index set. All adjacencies outside U are known, as are the residual degrees inside U, obtained by subtracting known incident edges from d_i. The degree test can force more edges independent of type. If U is a forest, a leaf's unknown incident edge is forced by its residual degree, and induction gives the original graph. More generally, if each component of U is a tree or a unicyclic graph with an odd cycle, leaf peeling followed by the odd-cycle equations gives uniqueness. Indeed the difference of two solutions on a residual cycle satisfies x_(j-1)+x_j=0 at every vertex; on an odd cycle this forces all differences to zero.

**Threshold incidence patterns, including intersecting pair classes.** If for every F the true type graph P_F can be successively reduced by removing a vertex isolated or universal in the current graph, then the original deck is reconstructible without assuming distinct cards. It is enough to test whether this reduction can be carried out on the given labeled degree vectors r_(i,F). At every deletion a zero degree specifies no incident edges, and a degree equal to the number of remaining other indices forces all incident edges. Remove that index and subtract its forced contributions from the remaining degrees. If this runs to completion it leaves a unique labeled factor for each F. The true factor is guaranteed to follow the forced steps, so one need not assume an arbitrary assignment of repeated card copies.

In particular, suppose that whenever two pairs of removed vertices give isomorphic two-deleted graphs, those pairs intersect. A simple graph whose edges are pairwise intersecting is a star or a triangle after removing isolated vertices: take two incident edges, and an edge not through their center must join their other endpoints, after which any further edge must lie in the same triangle. Each such degree vector is uniquely assigned by the preceding forced steps. This recovers the intersecting-pair criterion of Bartha and Shuva without their distinct-card hypothesis. The more general threshold condition permits disjoint pairs to share a type; for example a type support graph with two universal vertices and at least two additional pairwise nonadjacent vertices meets the reduction criterion and has disjoint edges. We do not assert that every abstract threshold type support pattern occurs as a graph deck.

## 3. Even cycles resolved by triangle participation

The following extends the ambiguity criterion without a bound on orders or cycle lengths. Suppose each component of U has at most one cycle. Peel trees using the residual degrees. On a remaining cycle, a residual degree of zero or two forces both local incident values and reduces the remaining problem to paths. With all residual degrees one, the cycle is even, and the two remaining possibilities are its two alternating perfect matchings. Thus only a vertex-disjoint family of such cycles can remain ambiguous.

Let H_0 be the known graph after peeling, omitting all edges of those unresolved cycles. Every candidate supplied by the residual degree equations adds a perfect matching on each unresolved cycle. Consequently all its added edges form a matching, and no triangle contains two added edges. Its triangle participation vector is therefore the participation vector of H_0 plus a sum of contributions from the individual added edges. An edge uv contributes one at a vertex w outside {u,v} exactly when uw and vw are in H_0. It contributes the number of common neighbors of u and v in H_0 at each of its own two endpoints.

Fix a reference alternating matching in each unresolved cycle. For each cycle form its column of differences in participation vector between its two matching choices. The target participation at the omitted vertex of C_i is t_triangle(G)-t_triangle(C_i), so the deck determines it on the indexed vertices. Subtract the participation vector of the graph using the reference choices. The difference is the matrix of cycle columns applied to a zero-one vector of flip choices. If the columns are linearly independent, the flips are uniquely determined, and hence G is reconstructible. Independence is only sufficient: uniqueness of this particular binary solution suffices even in a rank-deficient system.

For a concrete recognizable sufficient condition for full rank, suppose that for each unresolved cycle some vertex outside all cycles is adjacent in H_0 to exactly the endpoints of one cycle edge and to no other vertex of that cycle, and to no two consecutive vertices of any other unresolved cycle. Its row in the cycle-column matrix is nonzero at exactly the indicated cycle. The different witnessed columns are independent. This illustrates a local certificate without any restriction on how long the unresolved even cycles are.

## 4. What the quotient factors do not tell us

The unknown factor family itself satisfies additional global constraints. For example, even before using triangles, any joint partition by degree-compatible factors induces a candidate adjacency graph with the correct labeled degrees. Let e=|E(G)|. For fixed i, summing the candidate adjacency formula over all partners gives

> (n-1)d_i + (2e-d_i) - (n-1)e + sum_F r_(i,F)|E(F)|.

The last sum is (n-3)|E(C_i)| because it sums edge counts of every vertex-deleted subgraph of C_i. Substituting |E(C_i)|=e-d_i gives d_i. Thus the degree sequence is automatic and does not certify the factor relaxation. Similarly a candidate must still realize the triangle joint counts and the original card isomorphisms. The theorem in Section 3 uses a sufficient uniqueness check that all genuine reconstructions pass; it never promotes a locally feasible but unresolved factor family to a true reconstruction.

## Prior art and audit

[Bartha and Shuva, 2014, §5 and Theorem 5.2](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/04-bartha-shuva-final.pdf) use the graph of two-deletion incidences on distinct cards and reconstruct under an additional pair-overlap condition that makes the type graphs stars or triangles. Their Theorem 4.3 already uses edge counts to determine adjacency of a specified deleted pair. These are direct precedents, not new claims here. The present route uses degree-constrained factor support on indexed copies even when card types repeat, permits unresolved pair types when adjacency is forced, and gives a cycle-rank criterion using reconstructible triangle participation. [Dufresne et al., arXiv:2604.16567](https://arxiv.org/abs/2604.16567) survey the open problem and approaches through reconstructible invariants. Exact priority for the stated combination remains uncertain.

The audit checked cardinalities for repeated card copies, the sign in the adjacency formula, simultaneous safety of type-forcing updates, odd-cycle uniqueness, and linearization on even cycles by the matching property. It also checked that motif counts alone are used only as necessary restrictions. Outside these criteria, unresolved incidence and adjacency may remain.
