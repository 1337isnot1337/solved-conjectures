# Mixed-singleton closure of the scalar F4 5f core

29 December 2026. Restricted progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). All scalar quadratic-pencil cases of the five-type F4 core 5f now reconstruct, with arbitrary graph order and exterior. The nonscalar case remains open, but the repeated mixed-pair structure gives a new necessary midpoint restriction there too. Self-audit only; no independent review, formal verification, or priority claim.

## 1. The mixed pair forces an invariant line of the midpoint

Use the notation and hypotheses of [scalar leaf reduction](RANK-FOUR-F4-LEAF-SCALAR-REDUCTION.md) and [leaf support bound](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md). The ordinary invisible space K has dimension four, the full-rank discrepancy is D=f odot l+k odot g, where x odot y=xy^T+yx^T, and the midpoint F=(A+A')/2 preserves the perpendicular disjoint-support shores L=span(f,g) and R=span(l,k). The 5f R types are k,l-k,l+k. Suppose l has support two. This includes the final possible scalar remainder. **No scalar assumption is needed in this section.**

Call the two mixed sites i,j. By balance, after a sign choice l_i=1, l_j=-1. The signed mixed evaluations force k_i=k_j in {1,-1}; consequently l and k are orthogonal. All entries within R are unchanged binary adjacency entries, because D vanishes there. In particular F_ii=F_jj=0 and F_ij=F_ji=c in {0,1}. Since l is supported exactly on i,j,

    (Fl)_i=-c l_i,     (Fl)_j=-c l_j.

But F preserves R, so write Fl=a l+b k. At i,j, adding these two equations gives 2b k_i=0. Thus b=0 and Fl=-c l. Symmetry of F and l perpendicular to k imply Fk is also a scalar multiple of k. The midpoint on R is diagonal in the normalized basis (l/||l||, k/||k||).

This argument concerns the actual midpoint, not a signed switching of either simple graph. It is valid with any number of other sites, including pure k, leaves and exterior: none contributes to Fl at i,j since l vanishes there.

## 2. Scalar closure

By the prior [scalar leaf reduction](RANK-FOUR-F4-LEAF-SCALAR-REDUCTION.md), the only surviving scalar 5f case has f4, g2, l2, k4 and nonzero midpoint f-g coupling. We give a contradiction, in fact one that does not need those precise norms.

Both parents are annihilated on K by the same monic quadratic p(z)=z²-sz+t. Subtract their quadratic identities. Since A'=F+D/2 and A=F-D/2, this gives

    FD+DF=sD.

In the orthonormal shore bases (f/||f||,g/||g||) and (l/||l||,k/||k||), D has cross block S=diag(||f||||l||,||g||||k||), with both entries positive. Write P=F|L, Q=F|R in those bases. The cross block of the preceding identity is

    PS+SQ=sS.

Section 1 proves Q is diagonal. Thus P is diagonal as well: its (1,2) entry times S_22 vanishes, and its (2,1) entry times S_11 vanishes. This contradicts the required nonzero midpoint f-g coupling. Equivalently, the additional coefficient epsilon appearing upon realigning the two-site g leaf must be zero. This closes the last scalar branch. Together with the previous proof it establishes scalar 6e and scalar 5f reconstruction, not either complete nonscalar core.

## 3. A nonscalar consequence

Still under the hypotheses of section 1, suppose g has two sites. If F also has zero coupling between f,g, then the original parents are isomorphic **without** the scalar quadratic hypothesis or the deletion matching argument.

Indeed, let P_g and P_l be the literal transpositions of the balanced two-site vectors g and l. Their product P_g P_l negates g and l, fixes f and k, and fixes K-perpendicular pointwise. It commutes with F, because F is diagonal in this orthonormal basis of K, leaves K-perpendicular invariant, and P_g P_l is identity there. It negates D under conjugation: each of f odot l and k odot g changes sign. Hence

    (P_g P_l) A (P_g P_l)^T=A'.

Therefore every possible nonscalar counterexample in the 5f subbranch l2,g2 requires nonzero f-g midpoint coupling despite zero l-k midpoint coupling. Since g has two sites, the coefficient of f odot g in F is then exactly +1/2 or -1/2: at any f site, the dot product of its binary entries to the two g sites with g is an integer in {-1,0,1}, and equals 2 times that coefficient times the signed f entry. This is only a necessary restriction. It does not prove the nonscalar branch.

## 4. Audit, source boundary and publication status

The key eigenvector relation uses the zero diagonal and unchanged symmetric entries on the two mixed sites, not a rank estimate or arbitrary approximation. Orthogonality l·k=0 follows because their equal-magnitude mixed entries have opposite l signs and equal k signs. The scalar subtraction is an identity on K, which is invariant under both parents; it imposes no condition on the main spectrum or on D² being scalar. S is diagonal and invertible by the disjoint supports of f,g and perpendicular l,k. In the nonscalar observation the two literal transpositions are disjoint, and preserve K; no assertion about matching relabeled cards is needed. The earlier scalar proof uses hypomorphism and gives the exact exhausted alternatives. No finite order enumeration is needed.

Primary classification: [Stanić, Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). Earlier [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited, full retained arguments unavailable. [Leandre Rutz, aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), [Zenodo 25721868](https://zenodo.org/records/25721868), published Dec 28, indexes an all-distinct-walk reconstruction claim. Repeated direct aiXiv page, Zenodo API and DOI opens were inaccessible today. The indexed abstract is the only substantive text seen; no proof validation or priority claim. This mixed singleton case necessarily has a repeat in its full walk response (e_i-e_j is a multiple of l in K), so the claimed all-distinct result does not directly cover it. General Kelly–Ulam remains open; prior-art coverage is bounded. Retain on research, no independent review and no main release.
