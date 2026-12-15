# Kelly–Ulam: binary trades in the rigid-block neighbor equations

**2026-12-15.** Restricted comparison of completions of a recovered and aligned A-deletion card. Written proof and self-audit only. No general solution, independent review, formal verification or priority claim.

## 1. Exact one-block difference

Keep the [neighbor-equation setup](RIGID-BLOCK-NEIGHBOR-EQUATIONS.md). A visible row is the full row into A with the missing coordinate a erased, together with the old B color. Suppose all ambiguity is within one visible row class U. Fixed vertices of that same visible row are allowed outside U. Every vertex outside U has a fixed record, and for each of the two bits in U there is one common full neighbor record. Assume both records are eligible at every vertex of U, and that the two records have identical full-color counts for all other visible rows. This last assumption can be weakened to requiring eligibility of any new bit after the changes below.

Write H for the B graph in the card, M for the adjacency matrix of H[U], and N for the incidence matrix from B outside U to U. Let d_i be the number of bit-1 neighbors in U reported by the record for bit i, and put lambda=d_1-d_0. Let x be any completion satisfying the inventory constraints, and let x' be another, both viewed as bit vectors on U. Their difference z=x'-x satisfies

    z entries in {-1,0,1},    sum(z)=0,    M z = lambda z,    N z = 0.

Indeed the full bit-1 counts of this row at U vertices are d_0+lambda x_u; fixed same-row contributions cancel on subtraction. At other vertices the record counts are fixed. The bit-1 multiplicity is fixed. Conversely, given x, any z satisfying the displayed conditions for which x+z is binary yields another completion meeting this inventory. Counts to all other visible rows do not change, nor do their demands at any U vertex under the following explicit condition: the two U records agree on every full-color count outside their own visible row. This condition is automatic if each other visible row has a single bit, and holds in the example below. The bit-0 counts within U follow by subtracting from fixed total counts. The sum condition preserves both record multiplicities. This is an exact difference test within the stated template, not a characterization of equal ordinary decks.

## 2. Sharp minimum changed-set size and the equality graphs

Let P and Q be the positive and negative supports of a nonzero z, and let h=|P|=|Q|. At u in P, the number of neighbors in P minus the number in Q is lambda; at u in Q the roles are reversed. Any vertex outside P union Q has equally many neighbors in P and Q, using both matrix equations. Thus:

- If lambda is nonnegative then h>=lambda+1. In equality, H[P union Q] consists of two disjoint cliques of size h.
- If lambda is negative then h>=-lambda. In equality, H[P union Q] is the complete bipartite graph with sides P and Q of size h.

The first inequality uses at most h-1 same-sign neighbors; equality forces all of them and no opposite-sign neighbors. The second uses at most h opposite-sign neighbors; equality forces all of them and no same-sign neighbors. These structures alone with outside balance give the corresponding homogeneous eigenvector. They only give a second binary completion if the signs can be added to a first completion, as in Section 1.

If h=1, necessarily lambda is 0 or -1. The two vertices have identical neighbors outside the pair, so swapping them preserves the whole card and gives isomorphic completions. At either equality structure, a swap fixing all outside vertices pointwise exists exactly when the multisets of outside-neighborhood subsets of P and Q coincide. Necessity follows by applying the swap to each vertex; sufficiency follows by matching equal subsets from P to Q and using the inverse on Q. The internal equality graph is preserved in both directions. This is a pointwise-fixing criterion; it does not assert every graph isomorphism must fix the exterior.

## 3. Interacting mixed rows have a norm-ratio obstruction

More generally index the visible row classes by i with B vertex sets U_i, and suppose that in each U_i there is at most one full record per possible bit, common to that class. A one-bit class has zero difference. Let z_i be the difference in U_i, h_i the number of its +1 entries, and M_ij the block of H adjacency from U_j to U_i. In a two-bit class i define delta_ij as the demand for bit-1 neighbors in class j when the bit at i is 1 minus that demand when it is 0. For a one-bit class i set delta_ij=0, since z_i=0. Every inventory-preserving binary difference satisfies

    M_ij z_j = delta_ij z_i,    sum(z_i)=0.

This is per full neighbor color, not just a sum over all j. In particular transpose symmetry gives

    delta_ij h_i = delta_ji h_j.

Proof: take the inner product of the first equation with z_i, reverse i,j, and equate the results by undirected adjacency. The squared norm of z_i equals 2 h_i. If h_i is positive and delta_ij is nonzero, then h_j is positive, the two deltas have the same sign, and h_j/h_i equals delta_ij/delta_ji. Consequently an inconsistent product around a cycle, an opposite-sign ratio, or a missing reverse coefficient rules out activity propagating along those nonzero coefficients. Integrality and inventory capacities give additional tests: h_i cannot exceed either bit multiplicity in its class, and if h_i>0 and i differs from j then h_j is at least the absolute value of delta_ij whenever that coefficient is nonzero. The diagonal bound is the sharper bound of Section 2. These are necessary conditions, not a sufficiency claim about the ratios.

## 4. Equality examples with genuinely different candidate graphs

For each s>=2 take U=P union Q with |P|=|Q|=s, and use either the two-clique or complete bipartite equality graph. For every pair (p_i,q_j) attach a marker m_ij adjacent to those two vertices and no others of U. Give each marker a pendant path of its own distinct positive length. These paths are paths within B and are otherwise disjoint. Attach the markers to the same surviving fixed A vertex x, and assign all path vertices empty A rows. Optionally take one additional B vertex w, isolated in H and joined only to a different surviving A vertex y. Use no other cross edges except from a: in the first graph join it to Q, and in the second graph to P.

Now use the erased card G-a. Choose B-internal degree for s(b) in the joint inventory notation of the preceding note. Each U vertex has the same B degree, the same number s of marker neighbors, and no pendant neighbor. Its demand to bit-1 neighbors in U follows its bit, with lambda=s-1 for two cliques and lambda=-s for the complete bipartite graph. Each marker sees one of each U bit and the first vertex of its own path; all other neighbor records are unchanged. The two graphs therefore have the same erased card and full row-neighbor inventory. Both are valid zero-one completions and the difference has exactly 2s vertices, attaining the lower bound.

The graphs are not isomorphic with A and B retained. Take rigid A to fix a,x,y. Markers identified by row {x} have distinct pendant path lengths in B. To see those lengths intrinsically, strip off the B leaves and isolated vertices until minimum degree is at least two: the remaining B graph is exactly U and the markers. So each marker must be fixed. The set of markers adjacent to p_i is the i-th row of the s-by-s marker array, while the set adjacent to any q_j is its j-th column. No row equals a column for s>=2. Hence no isomorphism can move the a-neighbor set from Q to P.

This construction can also be made ordinary. Choose A to be the complement of the three-armed tree of lengths 1, 2 and k for sufficiently large k, and a to be the longest tip. Its chosen deletion type uniquely identifies a, and both intact A and A-a are rigid. For fixed s the degrees of all B vertices are bounded independently of k and of the marker path lengths. Thus their triangle counts are bounded. In every card each surviving A vertex has at least |A|-5 neighbors within A, and among any such neighbors the nonedges are edges of a forest. Its triangle count within A consequently grows without bound with k. Take a fixed threshold between the B bound and the A lower bound for this construction. The ordinary deck determines the histogram of parent triangle counts and the omitted count per card; the card's number of above-threshold vertices equals the number of above-threshold survivors before deletion. Since deletion never raises triangle incidence, the threshold colors are canonical on any same-deck rival, as well as on these examples. The conclusion of nonisomorphism therefore also applies to the ordinary graphs.

Include w to see directly why the pair is not a counterexample to Kelly–Ulam. If the full ordinary decks agreed, the threshold coloring would agree, and in both colored decks a B-deletion card with the row {y} missing uniquely identifies deletion of w. But its removal leaves all the distinctive markers and attachments from a, so the same nonisomorphism proof applies to this card. The full decks are different. The sharpness is of the neighbor-equation certificate alone.

## Audit and source context

- The sign convention is z=new bit minus old bit. No same-sign vertex counts itself as a neighbor. The equality statements apply to the induced graph just on changed vertices, not to the whole mixed block.
- Records of markers can differ and remain fixed. In the example U itself is a single mixed bin under the degree signature; path vertices that happen to have empty visible rows are outside U and have lower B degree. If treating the whole empty visible row as a single class for Section 1, keep those path vertices fixed by their degree signatures and subtract their fixed contributions. The degree-two-or-less paths cannot be eligible for either degree-at-least-three U record. This leaves exactly the same M and N on the remaining unknowns.
- Difference eigenfunctions of two equitable colorings and their support bounds have substantial prior art, for example [Krotov–Vorob'ev, Perfect 2-colorings of Hamming graphs](https://doi.org/10.1002/jcd.21771) and [Valyuzhenich, Eigenfunctions and minimum 1-perfect bitrades](https://www.sciencedirect.com/science/article/pii/S0012365X20304143). The results audited here transfer the elementary signed-support constraints to a rigid-block reconstruction test, with outside balance and an explicit failing inventory. No priority is claimed.
- [Aravind–Monikandan](https://arxiv.org/abs/2601.00620) and [Dufresne et al.](https://arxiv.org/html/2604.16567v1#S3) treat the unrestricted conjecture as open. The scope and unresolved published claims checked previously are noted in [the rigid-block erasure checkpoint](RIGID-BLOCK-ERASURE.md).

**Next test.** Use proper colored motifs involving one marker and two mixed vertices, or use a whole B-deletion card, to distinguish balanced trades beyond the row-neighbor inventory.
