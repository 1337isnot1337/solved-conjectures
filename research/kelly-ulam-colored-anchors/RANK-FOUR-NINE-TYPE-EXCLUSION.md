# The maximal nine-type rank-four ambiguity is impossible

28 December 2026. Further partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This closes the entire maximal nine-projective-row-type branch of full-rank walk-corank-four ambiguity, including arbitrary signed twin multiplicities and arbitrary unchanged exterior. It uses [RANK-FOUR-NINE-TYPE-CORE.md](RANK-FOUR-NINE-TYPE-CORE.md) and strengthens its finite-active-core reduction by exploiting two permissible conjugators for the same actual card permutation. This does not close the smaller signed-core or rank-two branches or resolve the general conjecture. Self-audited, not independently reviewed or formalized; no priority claim.

## 1. Theorem and setup

No pair of simple graphs with equal ordinary vertex-deleted multisets, aligned by any matching of deleted card occurrences, can have a four-dimensional common walk-invisible space K and a rank-four adjacency difference D=A'-A with nine projective nonzero row directions.

Use the signed indicator representation D=P C P^T from the preceding grid theorem, with C=Omega tensor Omega, where Omega is the skew matrix on three indices with row sum zero and unit nonzero off-diagonals. Its nine nonempty classes X_ij form a 3-by-3 grid, and the changed sites in a deletion of v in X_ij are exactly the union Y of the complementary 2-by-2 cells. Note that P here is the signed indicator, not an isomorphism. The proof of the preceding theorem establishes the following independently of any size-array conditions:
- K=range(D)=P(L tensor L) with L=1_3^perp. In a tensor basis, coordinate evaluations at sites in X_ij are nonzero signed multiples of a_i tensor b_j, where each family comprises three distinct real projective lines in a two-dimensional space. Nonzero vectors in K have support in at least four grid cells, so all full rational walk responses are distinct.
- The diagonal-zero quadratic space on K is one-dimensional. By [ONE-DIMENSIONAL-QUADRATIC-PENCIL.md](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md), A|K and A'|K each have exactly two eigenvalues mu_+,mu_-, each of multiplicity two; at any active omitted v, all invisible eigenspaces of the card are simple. The full resolvent difference is a common scalar times D.
- For an actual matched v-card old-to-new isomorphism permutation U, the paired-fingerprint compression through unchanged sites gives a single even cycle of length at least four containing all Y. This uses dim(K intersect R^Y)=1, the distinct full responses and the two paired card invariants. Every actual U has rank(U-U^T)<=4.

We first improve the last rank bound to two, then use it for every active omitted vertex.

## 2. Two conjugators force a larger saturated skew range

Fix one active omitted vertex v. Set x=P_K e_v, a nonzero vector since D|K is invertible. Let x_+,x_- be its orthogonal projections on the two full invisible eigenspaces of A. Both are nonzero, by the proof of the pencil lemma: equality of the corresponding projection norms for A and A', from zero diagonal of D, would otherwise force D x=0.

The pencil lemma constructs a full orthogonal Q_1 conjugating A to A', identity on K^perp, fixing x and hence e_v, and with determinant +1 on K. Define S to be the orthogonal involution on K acting as +1 on the two-dimensional span of x_+,x_- and -1 on the respective perpendicular line in each two-dimensional eigenspace. Extend S by identity on K^perp. Then S commutes with A, fixes x and has determinant +1 on K. Thus Q_2=Q_1 S is another allowed conjugator. Both Q_j are nonidentity on K, since D is nonzero. Each fixes x and restricts to a nonidentity orientation-preserving orthogonal map on the three-dimensional x^perp in K. Each therefore has exactly a two-dimensional movement space range(Q_j-I) and a two-dimensional fixed space on K.

These two movement spaces are different. If they were equal, their orthogonal complements, the two fixed planes, would coincide. Every vector fixed by both Q_1 and Q_2 is fixed by S=Q_1^T Q_2. The common fixed plane would then equal span(x_+,x_-), the full fixed plane of S on K. In particular Q_1 would fix A x=mu_+ x_++mu_- x_- as well as x. But Q_1 conjugates A to A', so A'x=Q_1 A Q_1^T x=Q_1 A x=A x, giving D x=0, contradiction. Consequently the two movement spaces span all of

```math
K_v=K\cap x^\perp=\{h\in K:h_v=0\},
```

which has dimension three. Since they vanish at v, the same statement holds on survivor coordinates.

Restrict Q_j to the survivor blocks q_j. For the same actual permutation U of the matched card, put R_j=q_j^T U. It commutes with the old card, is orthogonal, and fixes its ones vector. All invisible card eigenspaces are simple, so each R_j is symmetric (it fixes all of the card walk space). We have the exact skew identity

```math
U-U^T=(q_j-I)R_j-R_j(q_j^T-I).
```

Each term on the right has rank two. If rank(U-U^T)=4 then equality in the sum-rank bound forces range((q_j-I)R_j)=range(q_j-I) to be contained in range(U-U^T); indeed the sum of the two ranges has dimension at most four and contains the four-dimensional skew range, so it equals that range. This holds separately for both j. Therefore

```math
K_v\subseteq\operatorname{range}(U-U^T)
\quad\text{if rank}(U-U^T)=4,
```

with K_v identified on survivor coordinates. This conclusion is stronger than using one conjugator's movement plane only.

## 3. Rank-four skew is impossible on the grid

The coordinate evaluation at any site of any grid cell other than the v cell is not proportional to the evaluation at v. Hence some vector in the kernel K_v of evaluation at v is nonzero at that site. In contrast all sites of v's own cell vanish on K_v. It follows that the union of supports of vectors in K_v contains every site in the other eight grid cells, at least eight sites.

Suppose rank(U-U^T)=4. The skew range of a permutation is supported precisely on its non-involutory cycles, and a cycle of length ell contributes floor((ell-1)/2) conjugate nonreal eigenvalue pairs. With two such pairs altogether, the supported cycle multisets have total size at most eight, with equality only for two four-cycles (a single cycle has length at most six; a triple plus four has size seven). The inclusion of K_v forces equality. In particular the other eight grid cells are all singletons, and the two actual four-cycles use exactly those sites: no exterior, no additional sites of v's own cell. One of these cycles is the full changed support Y, since all four complementary cells are singleton and their single compressed cycle has length four.

On a four-cycle the skew range consists of the two-dimensional space whose entries at opposite positions are negatives of one another. Consequently for an opposite pair of sites u,w in the Y cycle, every h in K_v must satisfy h_u+h_w=0. On K this means the sum of evaluation functionals at u,w is proportional to evaluation at v.

This is impossible for the grid tensor evaluations, even after including their nonzero signs. If u,w share a grid row, their sum belongs to the space a_k tensor R² with k different from the row of v. It is nonzero because the two lines are distinct, and cannot be a multiple of the v tensor with different first factor. The analogous argument applies if they share a column. Otherwise their two first factors are independent and their two second factors are independent. A sum of two nonzero rank-one tensors with both factor pairs independent has matrix rank two (use those pairs as bases, giving a nonsingular diagonal matrix). It cannot be proportional to the nonzero rank-one v tensor or zero. The signs only change nonzero coefficients and do not affect these arguments.

This contradiction excludes rank-four skew for every actual U of every active omitted vertex. Rank zero is also impossible because the single compressed Y cycle has length at least four. Therefore rank(U-U^T)=2. The only actual non-involutory cycle must be a four-cycle containing all Y, and |Y|=4. It has no unchanged-site migrants and every other cycle is a fixed point or transposition. Since this holds for each of the nine nonempty omitted cells, every 2-by-2 complementary cell-size sum equals four. Every cell is included in such a sum of four positive integers, so all nine grid cells are singletons. In particular the earlier possible size arrays 11,12,13 are eliminated.

## 4. Rank-two skew prohibits the equal-degree four-cycle

Continue with any active omitted vertex v, now with all grid cells singleton. Let N be the two-dimensional skew range of U, supported on its actual four-cycle Y. Write pi for coordinate deletion of v and L_0=pi K inside the survivor space (not necessarily the invisible space of the card). Its orthogonal complement consists of survivor vectors whose zero-extensions are orthogonal to K. Thus every such survivor vector is fixed by q_1 and q_1^T.

For any y,z in L_0^perp we have

```math
\langle y,U z\rangle=\langle y,q_1R_1 z\rangle
=\langle y,R_1 z\rangle
=\langle z,R_1 y\rangle=\langle z,U y\rangle .
```

It follows that the skew form of U vanishes when restricted to L_0^perp. A rank-two real skew form of range N is a nonzero scalar times the wedge of any orthonormal basis of N. Its compression to L_0^perp would be nonzero if the projections of those two basis vectors onto L_0^perp were linearly independent. Therefore those two projections are dependent, which means some nonzero vector of N lies in L_0.

In fact L_0 intersect R^Y is exactly the line containing the nonzero row D_v restricted to survivors. To verify this, extend any such vector to a K vector; the only possible additional nonzero coordinate is v. The two other cells in the grid row of v vanish and their two projective second factors are independent. Therefore the whole row of its bilinear array vanishes, including v. (One could use the column in the same way.) It is consequently a K vector supported only on Y. The dimension-one result from the grid proof applies. Because N is supported on Y, this shows D_v lies in N.

Recall that each changed row's signs are balanced inside every full degree level by the matched local degree histograms (section 5 of the grid-core proof). Four changed sites therefore have either one common full degree, or two different degree levels each with one positive and one negative sign. If all four degrees were equal, matching old to new local degrees on the actual four-cycle would have to alternate the signs D_vu: the old local degree is g_u-(1-D_vu)/2, and new is g_u-(1+D_vu)/2. Alternation makes the signs equal at opposite positions, whereas a vector in N has opposite values at opposite positions. This contradicts D_v in N.

If there are two degree levels with gap at least two, no old-to-new local degree match on the four-cycle can traverse the gap: matching u to w entails g_u-g_w=-(D_vu+D_vw)/2, whose absolute value is at most one. The actual four-cycle uses all Y and must connect the two levels, so the degrees must be adjacent. We conclude that in the full 3-by-3 grid of active vertices **every 2-by-2 subgrid has exactly two vertices of one degree and two of the adjacent degree**, with the degree values allowed to depend on the subgrid. This conclusion uses every active omission; none of the exterior degrees matter.

## 5. The degree grid is impossible

Write the nine full degrees as g_ij. Fix any pair of distinct grid rows. If some column in those two rows contains different degrees a,b, then for its 2-by-2 subgrid with either other column the condition derived above requires a and b adjacent and the other column to contain exactly a,b as well. Thus for this pair of rows every column contains two distinct adjacent degrees.

The only other possibility is that each column in the pair of rows contains two equal degrees, say d_1,d_2,d_3 for the three columns. But then for any two distinct columns their 2-by-2 subgrid would require their d values distinct and adjacent. Three integer values cannot be pairwise distinct and adjacent, so this possibility is impossible.

Hence for **every** pair of grid rows, their degree entries in **every** column differ by exactly one. Fix a column and consider its three degrees. They would be pairwise distinct integers all having pairwise difference one, again impossible. This final contradiction proves the theorem.

## 6. Scope, attribution and audit

The theorem rules out the entire maximal F6/nine-type case in Stanić's rank-four signed adjacency classification at full walk corank four. It does not eliminate the connected cores with at most eight projective directions, the disconnected two-rectangle rank-four configurations, or the rank-two alternative including larger cyclic invisible modules. The unrestricted Kelly–Ulam remains open. The signed classification is prior art from [Stanić, 2026, Theorem 4.3 and Figure 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272), DOI [10.26493/1855-3974.3666.43a](https://doi.org/10.26493/1855-3974.3666.43a). The [ProofAtlas working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) proposed quadratic-frame and higher-rank approaches; full retained proof unavailable. We credit those directions and do not claim priority on them. Today's bounded primary-source searches did not find an accepted resolution of this exact ordinary-deck branch. No independent review or formal verification.

Self-audit:
1. Q_1,Q_2 both conjugate the actual full adjacencies, fix e_v and ones, and preserve K. The determinant argument relies on dimension four and nonzero x. S is built using A's eigenspaces and fixes x; right multiplication preserves the needed conjugacy. Both movement planes have dimension exactly two, and equality would imply common fixed plane equal to Fix(S)|K and D x=0. Their span is K_v.
2. For the same actual U, both R_j commute with the card and are symmetric because each invisible eigenspace is simple; no full simple-spectrum hypothesis is used. Rank saturation applies to each skew decomposition separately, establishing containment of both movement planes in the actual skew range. This is the only use of rank-four saturation.
3. The tensor evaluations at distinct cells are independent as projective directions, so the support of K_v meets all sites of the other eight cells. At most two nonreal pairs with at least eight sites forces exactly two four-cycles, no migrants. The opposite-site equation holds for every vector in K_v, hence is a proportionality of full linear evaluations modulo the single v evaluation. The grid factor cases and nonzero signs exclude it.
4. Once rank-four skew is excluded, the compressed changed cycle uses the actual sole four-cycle. All cell sizes are one because each positive entry is in a complementary sum of four; no assumption on total graph order. Rank zero cannot supply a compressed cycle of length four. 
5. The rank-two skew compression argument uses L_0=pi K, not the card invisible space. Orthogonal complement vectors are fixed by q_1 because their full zero-extensions lie in K^perp. The vanishing compressed alternating form is equivalent to dependence of projected basis vectors and gives a nonzero intersection N intersect L_0. Its line identification uses the two vanishing cells in v's row and distinct factors to force the formerly omitted coordinate also zero.
6. Thus signs D_v lie in the nonreal plane of the actual four-cycle, ruling out equal-degree alternating signs. The two-adjacent-degree condition follows from the exact local-degree transition and sign balance without assumptions about equality of degrees across deletions. The last 3-by-3 argument covers all row pairs, including the all-monochromatic-column case. No numerical search, no assumption of exterior labeling, no general corank-four theorem. Keep on research.
