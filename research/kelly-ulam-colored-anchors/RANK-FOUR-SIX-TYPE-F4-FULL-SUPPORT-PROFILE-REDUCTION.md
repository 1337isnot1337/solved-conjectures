# Sign and full-support profile reduction for the nonscalar 6g reflection

30 December 2026. Partial structural theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining nonscalar 6g reflection, the two shores must be either both balanced, or both unbalanced six-site shores. If at least one shore has eight sites then exactly two of the three opposite row types have full changed rational support; the unique non-full type faces its size-four (large) type. When both shores have eight sites their large types are paired across the zero leading discrepancy block. If both shores have six sites, at least two full-support types occur on each shore. A finite exact certificate and an ordinary-card skew obstruction reduce the possible signed midpoint profiles from 4,096 candidates to at most 672, irrespective of exterior order or attachments. This does not close 6g or general reconstruction. Self-audited, no independent review, no priority claim.

## 1. Five local shapes and the binary cross block

Use [the nonscalar shore bound](RANK-FOUR-SIX-TYPE-F4-NONSCALAR-SHORE-BOUND.md), [eight-site motions](RANK-FOUR-SIX-TYPE-F4-EIGHT-SHORE-CYCLES.md), and [six-site motions](RANK-FOUR-SIX-TYPE-F4-SIX-SHORE-CYCLES.md). The disjoint invisible planes have three row types apiece. In the original F4 notation L=span(f,k), R=span(h,g), with discrepancy f odot h-f odot g+k odot g, and the midpoint preserves both shores. In the following basis the row representatives are

    t_a=(1,0), t_b=(0,1), t_c=(-1,-1),

on both shores, and the cross signed coefficient matrix is

    B=[[1,-1],[0,1]].

The actual signs on each type are ±1 times its representative. Since the signed plane annihilates ones, the sign sums on the three types are equal (t_a+t_b+t_c=0). At six sites the three types each have size two; the equal sums are zero (one plus, one minus each), or ±2 (same sign on every representative within each type). At eight sites the exact opposite-pair condition of the eight-site full-support theorem forces all types balanced, including the size-four type. Thus there are five possible local shapes:

- 6b: balanced 2,2,2;
- 6u: unbalanced 2,2,2;
- 8a, 8b, 8c: balanced with the indicated type of size four, the other two of size two.

Normalize the unbalanced common sign to plus. Negating a whole signed shore leaves its reflection and Gram matrix unchanged; if an odd number of whole-shore signs are negated, exchange the two parents to absorb the resulting overall sign of D. Balanced row signs can of course be ordered as plus/minus without changing any pair. Thus the normalized shape list covers either actual orientation of the original signed discrepancy. It does not perform vertex switching on the simple graph.

In a cross block between actual rows a,b, the leading signed entry D_(a,b)=a^T B b is either zero or ±1. For nonzero entries, the old adjacency A_(a,b)=(1-D_(a,b))/2 is forced; their midpoint entries equal 1/2. The only free bits are in the three type-by-type zero blocks. They pair the left types a,b,c with the right types c,a,b, respectively.

Let X_L,X_R be the two shore row matrices (their columns span the respective invisible planes). The midpoint cross block annihilates X_R and its transpose annihilates X_L because the midpoint preserves the shores. Multiplying the midpoint by two gives an exact finite condition on the free zero blocks: all changed entries equal one in the doubled midpoint, every zero entry is twice the corresponding old adjacency bit, and every row pair-sum in the signed X_R coordinates and column pair-sum in the signed X_L coordinates is zero. These conditions are separable by zero block, since each vertex is in exactly one zero type block. In particular, for two balanced six-site shores every zero 2x2 type block is constant: the row and column signed sums force its two entries equal. This strengthens the earlier [conditional cross-profile result](RANK-FOUR-SIX-TYPE-F4-BALANCED-COLLAR-REDUCTION.md), without the nonfixed-omitted-column condition.

The attached exact certificate enumerates the binary matrices of each free block, at most 4x4. The possible whole cross profiles for each ordered pair of shapes number 8, 24, 72 or 360, depending on the placements of size-four types. These counts need no bound on other vertices.

## 2. Midpoint matrices and full-support masks

For any one shore shape, put G=X^T X. Its coordinate reflection is Q=I-2X G^(-1) X^T, computed in the certificate with integer entries after multiplying by det G. There is at least one opposite full-support deletion in the nonscalar branch. The preceding six/eight-site motion theorems show its actual permutation on this shore is one six-cycle or two three-cycles when six sites, or two exact four-cycles when eight. The reflected residual Q U is symmetric. Thus these local permutations can all be enumerated over the actual six or eight sites, tested by the exact integer symmetry equality Q U=U^T Q. The unchanged induced shore adjacency H must commute with this permutation and preserve the signed plane; no exterior is involved in this implication.

An invariant binary adjacency H on a given shore permutation is exactly a union of unordered-edge orbits of that permutation. For each such union, test H X=X F_shore using the evaluations on the first representative of types a and b to read the coordinate matrix F_shore, and every row to verify the action. The resulting numbers of distinct matrices and reflection actions are:

| Shape | Symmetric residual cycle actions | Distinct F_shore matrices | Q-binary column alphabet |
|---|---:|---:|---:|
| 6b | 8 | 14 | 22 |
| 6u | 32 | 14 | 22 |
| 8a | 8 | 12 | 52 |
| 8b | 8 | 12 | 52 |
| 8c | 8 | 12 | 52 |

The matrices are integer by the actual representative rows. For any ordered pair of shapes, with local Gram matrices G_L,G_R and midpoint restrictions F_L,F_R, the original adjacency on common K has coordinate matrix

    A_K = [ F_L       -B G_R/2  ]
          [ -B^T G_L/2    F_R   ].

Indeed the discrepancy is the cross dyad X_L B X_R^T plus transpose, and the midpoint is block diagonal on K. This matrix need not be symmetric in the unnormalized basis, but it is the exact coordinate action of the real symmetric full adjacency. Enumerating the Cartesian product of these two local matrix lists over the 25 ordered shape pairs gives 4,096 candidates (an overcount of possible actual midpoint profiles; no realization is asserted).

To determine if a left row type t_i is full-support, evaluate the cross coefficients of the first three positive powers A_K^j on the vector u=(adj(G_L)t_i,0), j=1,2,3. This u is a nonzero scalar multiple of the orthogonal projection of a left site of that type onto K. A cross evaluation at a right row type is zero for the entire resolvent difference precisely when all three coefficients vanish: the power zero has no cross contribution, and Cayley-Hamilton of the four-dimensional matrix expresses every later power via the first four. Reflection on the opposite shore reverses the cross block, so there is no cancellation with the common orthogonal complement. The changed rational support equals the union of types whose evaluation is not identically zero; the full-support test checks all three. The right-side test is the same. The two full-support masks correspond via the paired zero leading blocks, since all other leading entries are nonzero and the resolvent difference is symmetric.

The 4,096 profiles distribute as 130 with no full-support type (the scalar branch already excluded by the earlier theorem), 60 with one, 1,056 with two, and 2,850 with three. The present certificate does not rely on the exact nature of the no-full-support candidates; it discards them by the proved general scalar reduction.

## 3. Exact cross-column count constraints with arbitrary exterior

For a fixed target shore define its alphabet of binary columns c for which Qc is also binary. The alphabet is exhaustively generated on its six or eight signed sites, giving the counts in section 2. A column is active if Qc differs from c, and neutral otherwise. Each opposite-shore vertex has an active column because its leading discrepancy row is nonzero; every other vertex outside the target shore has a neutral one because the signed discrepancy is supported on the two active shores.

For one of the enumerated full-support cycle permutations U, the symmetric involution b=Q U acts on this alphabet. The certificate checks directly that each action maps every alphabet member to another alphabet member and is an involution. This is a matrix/binary calculation on the local signed sites, not an assumption about how the exterior is permuted.

Let n_i denote the full multiplicity of alphabet column i from vertices outside the target shore. The cross profile of section 1 fixes all active multiplicities, with no extra active columns from arbitrary exterior. Neutral multiplicities, contributed by exterior vertices, are unknown nonnegative integers. If v is a full-support opposite-shore omission with old column c, its actual outside permutation is involutory, and the card cross equality gives a b-action of the above kind preserving the old survivor cross-column multiset. Consequently

    n_i-1_(i=c) = n_(b i)-1_(b i=c)

for all alphabet indices i. This is true whether the missing column is fixed by b or not. We do not infer a full isomorphism from a fixed missing column.

For a given target shape, cross profile and set of required full-support opposite omissions, test these necessary equations. Distinct old columns c among the required sites suffice (a repeated identical old column imposes the same existence constraint). For each c, choose one of the finitely many symmetric residual actions. A choice imposes a set of difference equalities n_i-n_j=1_(i=c)-1_(j=c) on the alphabet. The search checks joint feasibility by connected components with relative potentials: pick a root value per component, propagate every difference equation, reject inconsistent cycles or conflicting fixed active values. If a component has no fixed value, its free root can be chosen sufficiently large to make every count nonnegative; otherwise all implied values must be nonnegative. This is exact feasibility for arbitrary nonnegative integer neutral multiplicities, not a truncation of exterior cardinality.

Run this independently on the left and right target shores for each cross profile and each nonempty full-support type mask, with masks matched by the zero type-block pairing. Both must be feasible. Imposing independent neutral assignments on the two shores only weakens the necessary condition; the actual exterior would have to realize both simultaneously, so rejecting the relaxed problem is sound.

The complete reproducible program [sixg-full-support-profile-check.js](sixg-full-support-profile-check.js) combines the local matrix catalogue, matched masks and cross profile tests. Every computation uses exact small integers (the four-by-four power calculations use rational-free integer Gram adjugates, and the characteristic coefficients have exact integer divisions). It was directly run with the recorded assertions passing. Summary after applying count compatibility to the 4,096 midpoint profiles:

| Ordered shape family | Count-compatible midpoint profiles (each ordered pair) |
|---|---:|
| 6b,6b or 6u,6u | 180 |
| 6b,6u in either order | 0 |
| 6u,8(any) in either order | 0 |
| 6b,8(any) in either order | 42 |
| 8,8 with large types paired across their zero block (8a,8c; 8b,8a; 8c,8b) | 28 |
| other ordered 8,8 placements | 2 |

Total 708. Thus all mixed unbalanced/balanced pairs are excluded, irrespective of exterior. Among the survivors there are 36 with one full-support type; the rest have two or three. No three-full-support profile involving an eight-site shore passes the count test.

For audit, an independently implemented disjoint-set equality solver (active-neutral edges fixing neutral values and neutral-neutral equalities) gave identical count vectors for every shape pair and every mask. The graph-potential implementation in the attached program, which permits arbitrary integer-difference constraints, was also compared for every mask of every cross profile, giving zero disagreements (5,054 cached count instances). An independent four-by-four Cramer-determinant check tested the numerator at three distinct large integer resolvent values 50,51,52: since cross numerators have degree at most two, this gives an independent full-support decision. It gave zero disagreements on all 4,096 profiles. These are independent implementations by the same researcher, not independent mathematical peer review.

## 4. An ordinary-card exclusion of the 36 one-full-type survivors

The certificate checks that each of these 36 profiles has an eight-site target shore with a non-full-support omission whose leading discrepancy vanishes on a small (size-two) type of that target shore. Consequently its changed support consists of all six sites of the other two types. It also records that these profiles have precisely the following four monic characteristic polynomials of A_K, listed by their root multisets:

    {-3,-3,1,2}, {-3,-2,2,2}, {-3,-3,1,3}, {-4,-2,2,2}.

Each has exactly one double root and two simple roots. At any active omission the double eigenspace is visible, since the invertible cross block implies its projection onto either signed shore is injective and hence surjective (dimension two). The omitted direction sees at least two distinct roots because a nonzero vector in one shore cannot be an eigenvector with invertible cross coupling. Thus at most one simple invisible root is unseen at this omission.

We now give the uniform obstruction. Since the non-full rational cross row is constrained to the fixed line vanishing on the unchanged small type, its discrepancy is a nonzero scalar rational multiple of the leading signed vector s on the changed size-six support. In every actual permutation cycle the signed restriction of s belongs to the target plane by the paired rational cycle-sum argument. Vanishing on the small type forces it to be a multiple of this same line, so a nonempty restriction equals the whole s. All six changed sites therefore belong to one actual cycle C.

The regular conjugator q negates the whole target R plane, rank two away from identity, and fixes the omission. Write U=qB for the actual card permutation. Because at most one simple root is unseen, rank(skew B)<=2 and rank(skew U)<=6 as in the previous support theorems. The size-six cycle forces rank(skew U)>=4.

At rank six equality in the rank expansion puts R and the entire residual skew range into N=range(skew U). The latter contains the surviving original unseen eigenvector phi, whose opposite-shore projection has at least four nonzero sites (every nonzero signed shore vector meets at least two whole even types). Thus all eight target sites and at least four opposite sites are in the non-involutory cycle union. Rank six can accommodate at most twelve such sites, with equality only in three four-cycles. This contradicts the cycle C of length at least six.

At rank four, C has length exactly six, contains precisely the six changed target sites, and is the sole non-involutory cycle. All other motions are involutions. The residual skew expansion with B=qU shows

    B-B^T = (q-I)U - U^T(q-I) + (U-U^T).

Outside the target coordinate set, the first term has zero rows, and the last term is supported on C and also zero. The second term can be nonzero only on actual preimages under U of target sites. The six on C have preimages within C, leaving at most the two remaining target sites whose preimages can lie outside the target. Thus the exterior support of the entire residual skew range has at most two sites. If nonzero, this range would contain the original unseen eigenvector phi with four or more opposite-shore sites, impossible. Hence B is symmetric. The rank-four saturation of U-U^T=(q-I)B-B^T(q-I) then puts the whole target plane R into N, impossible because its support includes eight sites whereas N is supported on the exact six-cycle.

This eliminates every one-full-type profile, regardless of exterior. The argument needs only the visible-double-root bound supplied by the exact catalogue; no simple-spectrum assumption on the full graph.

## 5. Final profile implications and audit boundary

The remaining 672 profiles fall into the following families (counts include the ordered shapes, but not any exterior):

- both balanced six shores, or both unbalanced six shores: 96 two-full-type and 84 three-full-type profiles for each of those two ordered shape pairs;
- one balanced six and one eight: 38 two-full-type profiles for each of the six oriented large-type placements;
- two eight shores: 28 two-full-type profiles for each of the three ordered placements where the large types face each other across the zero leading block.

No other profiles pass. On every eight shore the unique non-full opposite type faces its large type, hence has four changed sites. On both-six shores there are at least two full-support types. These are necessary midpoint/column-profile conditions, not sufficient realizations. In particular no elimination of the remaining 6g branch is asserted. The unrestricted reconstruction conjecture and other signed-core types remain open.

This result uses the exact signed classification and previously proved full-support motion lemmas, not enumeration of total graph orders. The finite core consists only of the forced six/eight-site shores, invariant edge orbits, and cross type-block bits; every possible external neutral multiplicity remains an unknown nonnegative integer, and the card-column condition is checked even for fixed omitted columns. The sign normalization and paired-mask correspondence are explicit. The spectral matrices are unnormalized but their coordinate actions are exact, and the Cramer cross-check uses a numerator of degree at most two. The one-full-type ordinary-card argument retains original fixed/unchanged participants and does not infer a full isomorphism from a cross-column condition.

Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas prior low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable), and [Shabbir's GM-switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, linked text unavailable). Renewed primary-source review includes [Dufresne et al. 2604.16567](https://arxiv.org/abs/2604.16567). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposes reconstruction for distinct walk responses without rank restriction. This 6g branch does have distinct full responses, so there is potential overlap or subsumption; indexed abstract accessible, full manuscript unavailable, no validity or priority conclusion. No exact earlier profile certificate located in bounded review. Self-audited only, no independent review/formal verification, no priority guarantee. Retain on research.

## 6. Unseen quadratic refinement for the surviving eight-site shores

A further exact check localizes the next obstacle. Among the 672 remaining profiles, 312 involve an eight-site shore (228 with sizes six/eight, 84 with sizes eight/eight). For every nonfull omission type facing such an eight-site shore, its projected vector u has cyclic dimension exactly two. There are 396 such directed profile/type occurrences (count the two orientations separately for eight/eight). The updated attached certificate checks this directly: u and A_K u are independent, and solving the exact two-coordinate system gives integers tau,nu with

    A_K² u=tau A_K u-nu u.

All four coordinates are checked. Divide the exact four-dimensional characteristic polynomial by Z²-tau Z+nu. The remaining unseen-plane monic quadratic is q(Z)=Z²+a Z+b. It is irreducible over the rationals in every case and differs from the visible quadratic (positive nonsquare discriminant checked exactly, and unequal coefficients). The following counts are the complete table of directed occurrences, with "split" meaning the visible invariant plane is the sum of one pure direction in each original shore. This is detected by F_source u being proportional to u: subtract its pure-source component from A_K u to obtain the nonzero pure-target direction in the cyclic plane. The orthogonal unseen plane then also splits along the shores.

| Plane type | a | b | Occurrences |
|---|---:|---:|---:|
| split | 0 | -5 | 42 |
| split | -1 | -5 | 48 |
| split | 1 | -5 | 72 |
| split | 2 | -5 | 36 |
| split | 0 | -6 | 36 |
| split | 2 | -4 | 42 |
| split | 3 | -3 | 48 |
| split | 1 | -7 | 24 |
| split | 4 | -1 | 12 |
| split | -2 | -4 | 12 |
| coupled | 1 | -7 | 24 |

All actual omitted directions of one row type are proportional; no changes in root visibility are hidden by the signed normalization. Since the two quadratic factors are coprime and the visible cyclic plane is two-dimensional for a real symmetric operator, its two roots are distinct, so the full four-dimensional invisible spectrum is simple. The two unseen roots are conjugate irrational algebraic integers.

Consequently any rational regular orthogonal card conjugator fixing the omitted vertex has residual skew rank either zero or four, not two. Indeed its residual with an actual integer permutation is rational, and the skew range is a rational invariant subspace of the integer card adjacency. Rank two could only be supported on the two-dimensional invisible card eigenspace at a single unseen simple root lambda. Its trace 2lambda would be irrational, impossible for a rational matrix in a rational basis of that range. This is the same rational invariant-range argument used in the [coupled 6e closure](RANK-FOUR-F4-COUPLED-UNEQUAL-6E-CLOSURE.md).

In the 372 split occurrences we can take two complementary rank-two conjugators at the nonfull deletion: negate the whole target plane (both its visible and unseen lines), or negate its visible line and the unseen source line. They both fix the omitted coordinate since the unseen source line vanishes there. Their relative factor negates the entire unseen quadratic plane, toggling determinants in either possible two-dimensional unseen-root card block. Thus the two rational residual skew ranks sum to at most four. Since each is zero or four, at least one is symmetric. Each has a rank-two conjugator, and therefore the actual permutation has skew rank at most four.

In fact if the whole-target reflection has symmetric residual and rank(skew U)=4, saturation puts the entire eight-site target plane into the skew range. There must be exactly two four-cycles across all eight target sites. The scalar nonfull row changes the four small-type sites, and their signed restriction must lie on one whole signed line; hence they form one exact four-cycle. Its signed line s has entries ±1 on that four-cycle and zero on the large type. In the perpendicular target signed line t, the four small-type entries likewise have equal nonzero absolute values (the large type has double that magnitude, from the Gram matrix of sizes 4,2,2 and the signed relation). The two restrictions on C are nonproportional and perpendicular, because t is perpendicular to s; both belong to its skew plane by saturation. The quarter-turn therefore maps the restriction of t to a nonzero multiple of s. This gives s^T U t nonzero, whereas symmetry of the whole-target residual implies U maps the negated target plane to its perpendicular on the quarter-turn skew range. Contradiction.

Thus for split occurrences the nonfull rank-four motion must have nonzero skew four for the whole-target residual and symmetric complementary residual; saturation with the latter puts the changed four-site line and the unseen source line in N. This in particular forces two exact four-cycles when the unseen source line has four sites (as in these profiles); the scalar support argument puts the changed line in its own four-cycle. Rank two and the 24 coupled occurrences still need analysis. These refinements are structural rather than a resolution of 6g, and require no assumption on exterior adjacency. The polynomial division check and split test are in the updated certificate; a separate direct calculation of the 396 two-coordinate systems gave identical coefficients and counts, with no failures or equal visible/unseen factors. Self-audited only.
