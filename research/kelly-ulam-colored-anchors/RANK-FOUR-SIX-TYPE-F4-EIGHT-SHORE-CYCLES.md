# Forced actual card cycles at an eight-site nonscalar 6g shore

29 December 2026. Partial structural theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining nonscalar reflection branch of 6g at ordinary walk corank four, suppose one shore has eight sites, with type sizes 4,2,2. At every matched deletion of the opposite shore whose rational discrepancy changes all eight sites, any actual card permutation has exactly two non-involutory cycles, both four-cycles and both entirely on the eight-site shore. Each alternates a pair from the size-four type with the pair of one of the two size-two types. Opposite sites have opposite signed evaluations; the orientations of the two cycles satisfy an exact determinant cancellation. The commuting residual orthogonal map on the card is symmetric. This is a necessary structure, not a reconstruction theorem. Arbitrary exterior remains allowed. Self-audited; no independent review, formal verification, or priority claim.

## 1. Setup and the possible skew ranks

Use the [6g dichotomy](RANK-FOUR-SIX-TYPE-F4-BIPARTITE-PENCIL.md), [scalar closure](RANK-FOUR-SIX-TYPE-F4-BIPARTITE-SCALAR-CLOSURE.md), and [nonscalar shore bound](RANK-FOUR-SIX-TYPE-F4-NONSCALAR-SHORE-BOUND.md). In the remaining branch the common invisible space is K=L+R, an orthogonal direct sum of two planes with disjoint site supports. Each has three distinct projective row types, all even, and each has six or eight sites. Let the right shore R have eight sites, and v be an omitted left site for which all eight right sites have nonzero entries of the full rational resolvent difference column T e_v. Such a left type exists by the full-support lemma (section 1 of the preceding shore bound).

Let U be any actual permutation conjugating the old v-deleted card to the new one. Let q be the survivor restriction of the full reflection negating R and fixing its orthogonal complement. This orthogonal card conjugator fixes ones; rank(q-I)=2. Write U=qB, with B orthogonal, commuting with the old card and fixing its ones walk space.

The preceding theorem shows that every full-support omission sees at least three distinct invisible roots, so at most one simple invisible root is unseen at v. In particular rank(B-B^T)<=2. If this rank is two, its range is the full two-dimensional invisible card eigenspace at the one unseen simple root theta. This range contains the survivor restriction phi of a nonzero original invisible eigenvector at theta, which vanishes at v. Its projection onto each shore is nonzero, since the cross block of the parent restriction to K is invertible. Its left projection occupies at least four surviving left sites, by the minimum two whole even types on that shore.

Denote the skew range N=range(U-U^T). Every right site lies in an actual cycle of U of length at least three, because every paired rational point changes and the full responses are all distinct. The exact expansion

    U-U^T=(q-I)B-B^T(q-I)+(B-B^T)

bounds skew rank by six. Eight changed sites require skew rank at least four, since the non-involutory cycles occupy at most twice the skew rank. Real skew rank is even. Therefore precisely ranks four and six must be considered.

## 2. The rank-six possibility is impossible

If rank(U-U^T)=6, all terms in the rank upper bound 2+2+2 saturate. The skew range contains both R=range(q-I) and range(B-B^T): the range of a sum is contained in the sum of its term ranges, and that sum has dimension at most six, equal to the dimension of the range of the sum. In particular it contains the original invisible vector phi described in section 1.

Thus the union of its non-involutory cycles includes eight right sites and at least four distinct left sites (where phi has its minimum support), at least twelve total. Rank six allows at most twelve. Equality in the cycle-size bound holds only for cycles of length four: for ell>=3 the inequality ell<=4 floor((ell-1)/2) is equality exactly at ell=4. Hence the non-involutory cycles are exactly three four-cycles.

The following linear algebra excludes this saturation. N is invariant under U (a permutation is normal and commutes with its transpose), and U restricted to N is an orthogonal quarter-turn J with J²=-I and J^T=-J: each four-cycle contributes its two-dimensional eigenspace for i,-i, and the other permutation eigenspaces contribute nothing to N. Since R is contained in N, q preserves N and on it is the reflection negating R. Also B=qU preserves N. Decompose N orthogonally as R plus S=N intersect R-perpendicular, of dimensions two and four. On N,

    B-B^T=q J+J q
        = [ -2 J_RR      0     ]
          [     0      2 J_SS  ].

The total skew rank of B is two. The compression J_SS has rank at least two: its kernel consists of s in S for which J s belongs to R, and as J is invertible this kernel has dimension at most two. A four-dimensional S therefore has compression rank at least two. Since the two diagonal blocks in the displayed skew matrix have disjoint ranges, J_RR must have rank zero. It follows that range(B-B^T) intersect N is perpendicular to R. To be explicit, B and B^T both preserve N and its perpendicular, the rank-two block on N already accounts for the entire rank of B-B^T, and its range is contained in S.

But phi lies in this range and has nonzero projection onto R. This is a contradiction, ruling out all rank-six actual permutations under the eight-site full-support hypothesis. This obstruction uses the actual equality case of the cycle-size bound, not an assumption that an arbitrary permutation has only four-cycles.

## 3. At rank four the residual is symmetric and the cycles alternate types

Now rank(U-U^T)=4. The eight changed sites exhaust the cycle-size bound. Hence there are exactly two four-cycles, both entirely on the right shore, and every other site is fixed or in a transposition. Both U and q preserve the coordinate space of the eight right sites and its orthogonal complement; q is identity on the latter. Consequently B=qU acts there as the involutory outside permutation, so range(B-B^T) is entirely supported on the right shore. If its rank were two it would contain phi with its nonzero left projection, impossible. Thus B is symmetric.

With B-B^T=0 the skew expansion in section 1 again saturates 2+2=4, giving R inside N. The skew range of a four-cycle consists exactly of vectors whose values on opposite positions are negatives of each other; it is spanned by the two opposite coordinate differences. Thus for every u in R, evaluations at opposite sites of either cycle negate. The signed row types are projectively distinct and within each have magnitude-one signed coefficients, so each opposite pair belongs to the same type and has opposite actual signs. All four opposite pairs consist of two pairs from the large type and one from each small type.

As before U|_N=J with J²=-I and J^T=-J. Symmetry of B=qU implies qJ+Jq=0 on N, which implies J maps the plane R into its perpendicular in N. Equivalently

    <u,Jw>=0  for every u,w in R.

For clarity, choose two independent signed columns spanning R. Denote their two-entry row evaluations on the four opposite-pair representatives by t_1,t_2,t_3,t_4 (changing the representative changes its sign). With the pairs ordered cycle by cycle, and using normalized opposite differences as orthonormal pair directions, the bilinear alternating form induced on this column plane by J is, up to the common nonzero factor two, the sum

    epsilon_1 det(t_1,t_2)+epsilon_2 det(t_3,t_4),

where epsilon_1,epsilon_2 are the two rotation signs of J in the respective ordered pair bases. This follows by writing a four-cycle on the two normalized opposite differences; it takes the first to plus or minus the second and the second to the negative of that image's sign times the first. A column has coordinates sqrt(2) times its representative evaluations in these axes. The expression must vanish by the preceding orthogonality.

If the two pairs of the large type lay in the same cycle, its determinant would vanish (its two pair evaluations are proportional), while the other cycle would contain the two distinct small types and have nonzero determinant. This contradicts cancellation. Therefore each cycle contains precisely one opposite pair of the large type and one of a different small type. In the actual cyclic order the two types alternate, with opposite signs at opposite positions. The determinant relation above constrains the two orientations; it makes no assumption that all type signs can be switched in the ordinary adjacency.

## 4. What remains and audit

For every full-support deletion facing an eight-site shore, the actual non-involutory cycle structure is now fixed up to the partition of the large type into balanced opposite pairs and the constrained orientations. In particular there is no possible rotation at an unseen card eigenvalue: the residual B is symmetric even when the omitted coordinate has one unseen simple invisible root. Six-site shores and omissions that do not have all three types changed are not covered by this theorem. The exterior permutation can still have transpositions; no global graph isomorphism is asserted, and the nonscalar branch remains open.

Audit: the equality range argument uses only rank subadditivity and dimensions, not an assumption that the term ranges are orthogonal. At rank six it forces an actual twelve-site cycle union, so the quarter-turn argument applies on its skew range. The compression J_SS has the required rank by invertibility alone. At rank four, U preserves the entire right coordinate shore because it is exactly the union of the two cycles; this is why B's possible skew range cannot include left support. The determinant cancellation follows from symmetry of qU and orthogonality in the normalized opposite-difference bases, not just from sign-balance or degree transitions. Repeated roots, arbitrary exterior, and unseen card roots are handled under the precise earlier hypotheses.

Underlying signed rank-four classification: [Stanić, Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). Prior [ProofAtlas low-corank spectral approach](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited; retained proof inaccessible. The renewed Dec 29 check included [Heinrich et al. interval graph reconstruction](https://arxiv.org/abs/2504.02353), [Zinchenko 2611.13728](https://arxiv.org/abs/2611.13728), [Searns 2611.32711](https://arxiv.org/abs/2611.32711), and [Farrugia 2612.33579](https://arxiv.org/abs/2612.33579). These are other structured classes or walk-matrix reconstruction; [Open Proof Network](https://openproofnetwork.org/problems/reconstruction-conjecture/) and ProofAtlas still record the full statement open. No exact earlier result found in the bounded ongoing review, no priority guarantee. Keep on research pending independent review.
