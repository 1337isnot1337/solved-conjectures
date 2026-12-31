# Internal-tiny versus eight: every split endpoint pencil is excluded

31 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). All 16 split-pencil tuples of the mixed-versus-eight connected signed path with tiny internal type are impossible. Together with the [reverse profile filter](RANK-FOUR-PATH-MIXED-EIGHT-REVERSE-FILTER.md), only two full-row coefficient pairs remain in this size orientation; the opposite size orientation (tiny endpoint) still has 48 necessary profiles. Arbitrary graph order and exterior.

## 1. Split matrices and two rational conjugators

Use the notation of the reverse profile filter. The signed path y–z–x and y–w has y size two, x,z,w size four, with D=y odot (z+w)+x odot z. The 16 split tuples have b=(0,2,0,2) and rational support full=(1,0,1,0) in order y,x,z,w. The x and w cyclic spaces are orthogonal invariant two-planes. Write L=(a,b,c,d), R=(e,f,f,k). The previous exact filter lists all 16; inspection of those integer tuples (or directly comparing the two-plane invariance) gives

    f=±1, b=-2f, c=-f, e=a-f,
    A x=d x+h,       h=-2f y-2z,
    A h=6x+(a-2f)h,
    A w=k w+g,       g=-2y+f z,
    A g=3w+(a+f)g.

These equations are in unnormalized signed indicators, with squared norms ||x||²=||w||²=||z||²=4, ||y||²=2, ||g||²=12, ||h||²=24. Direct multiplication by the verified four-by-four restriction gives the displayed coefficients. In particular V=span(x,h) and W=span(w,g) are orthogonal and span K, with four distinct simple invisible roots as already verified by exact Krylov ranks and visibility. Both roots in each plane have nonzero projections on its two basis directions. At an x omission v the unseen roots are precisely the two W roots, and their original invisible eigenvectors have nonzero y,z,w components and vanish at v.

Use actual old-to-new card permutation P at v and conjugators

    q_1=Q_z Q_w,
    q_2=q_1 Q_W=Q_z Q_g.

Here Q_W commutes with A; q_2 fixes w and acts on span(y,z) as a proper rotation with cosine -1/3. In particular its transpose has restriction-compression on the z coordinate block equal to identity on z-perp and multiplication by -1/3 on the z line. This follows directly from Q_g=I-g g^T/6, Q_z=I-z z^T/2. Both conjugators are rational, fix the omitted vertex and survivor ones, and have rank-two movement spaces respectively span(z,w) and span(y,z).

Set B_i=q_i^T P. They commute with the old card and fix its card walk space. By the apex bound, only the two unseen simple W roots can have rotating invisible card eigenspaces, each of dimension at most two; each nonzero residual skew block contains the original unseen eigenvector. From B_2=Q_W B_1 their determinants have opposite signs on each possible two-dimensional invisible eigenspace. Hence the sum of residual skew ranks is at most four. If the W characteristic quadratic is irreducible over Q, conjugacy of its roots implies at least one residual is symmetric by the rational rank argument in [the all-four endpoint closure](RANK-FOUR-PATH-ALLFOUR-ENDPOINT-CLOSURE.md). The argument below also handles the reducible case.

The full cross-resolvent discrepancy from x at this omission is nonzero precisely on z. Indeed the cross projection of V is supported on z and the leading x–z incidence discrepancy is nonzero. All four z sites have distinct full responses. Their paired-line compressed cycles are signed-balanced and each has at least four changed sites. Thus all four are on a single actual non-involutory cycle. Denote N=range(P-P^T).

## 2. Two useful obstructions for actual pure four-cycles

First suppose P has the exact four-cycle on z, regardless of other motions. A balanced four-site sign vector on a cyclically ordered four sites either has opposite signs at opposite positions (belongs to the quarter-turn skew plane), or has alternating signs (the rotation's eigenvalue -1 line). In the first alternative Q_z P_z is symmetric on z (reflection in one line of the quarter-turn plane); in the second its skew is nonzero but has range perpendicular to z. The first residual B_1 is block diagonal on the z coordinate block versus its complement because P and q_1 both preserve that block. In both alternatives its entire skew range has z projection perpendicular to z. Any nonzero residual skew at an unseen W root contains its original invisible eigenvector with nonzero z projection proportional to z, impossible. Consequently B_1 must be symmetric, and its z-block symmetry forces z into the quarter-turn skew plane.

If skew(P) had rank two, all motions off that z four-cycle would be involutory. B_1 symmetry there implies that involution commutes with Q_w, so P w=±w. Then B_1 w=∓w. Since w generates W under the old card adjacency (its own image is k w+g), B_1 acts scalarly on W. But P g=q_1 B_1 g would have z component proportional to z, whereas a pure z quarter-turn sends z to its orthogonal quarter-turn vector, and P preserves the z coordinate block. The coefficient f of z in g is nonzero. Contradiction. Thus rank two (and of course rank zero) is impossible.

Second, suppose P is two pure four-cycles on z and w, with both signed lines in their skew planes. Then B_1 w=P w is a nonzero signed vector on w perpendicular to w, so belongs to the full walk space M=K-perp. We prove this is impossible even without assuming B_1 symmetric. Let theta_1,theta_2 be the distinct unseen W roots, phi_i their normalized original invisible eigenvectors. Write w=gamma_1 phi_1+gamma_2 phi_2 with both gamma_i nonzero. Each card vector B_1 phi_i is a card invisible eigenvector at theta_i. Extend it by zero at v and call it eta_i. For some real alpha_i the full equation is

    (A-theta_i I) eta_i = alpha_i e_v.

Consequently its V projection is alpha_i (A|V-theta_i I)^(-1) u, where u=P_V e_v is nonzero and cyclic on V (both visible projections are nonzero). The two resulting resolvent vectors (A|V-theta_i I)^(-1)u are linearly independent: on the two distinct V eigenlines the coordinate ratios differ because theta_1 != theta_2, neither equals a V root, and both components of u are nonzero. But the zero extension of B_1 w lies in M, so its V projection is zero. From gamma_i nonzero and the independence just proved, alpha_1=alpha_2=0. Then each eta_i is a full invisible eigenvector at its root (it is orthogonal to full ones), so belongs to W. It follows that B_1 w belongs to W, contradicting its nonzero membership in M. This rules out the two pure four-cycles without any assumption about exterior equalities or other main eigenvalues.

## 3. If one residual is symmetric, rank four is impossible

The exact expansion for either conjugator is

    P-P^T=(q_i-I)B_i-B_i^T(q_i^T-I)+(B_i-B_i^T).

If one residual is symmetric, rank(skew P)<=4. Rank two was excluded above. At rank four for symmetric B_1, equality puts z,w in N, hence eight necessary sites in exactly two four-cycles. The scalar changed z row forces all z sites into one cycle and the other cycle is w. The second obstruction of section 2 applies.

At rank four for symmetric B_2, equality puts y,z in N, hence six required sites. The actual cycle containing all four z sites cannot have length five: this consumes the whole skew rank four on five sites. A six-cycle would consist exactly of z4 and y2; each vector of its skew range balances separately on each parity class. The two opposite y signs must be on the same parity class, leaving exactly one z site on that class and contradicting z in N. Longer cycles exceed the rank budget. Therefore z is an exact four-cycle and z belongs to its two-dimensional skew plane. The compression of q_2^T onto that plane is identity perpendicular to z and multiplication by -1/3 on z. Write this compression C and the quarter-turn there J. The skew part of the z-plane compression of B_2=q_2^T P is

    C J + J C = (1-1/3) J,

nonzero. Indeed in an orthonormal basis containing the signed z line, C=diag(-1/3,1) and J the usual quarter-turn. This contradicts symmetry of B_2. No assumption that q_2 is an involution is used.

Thus a symmetric residual is impossible, which already excludes every irreducible unseen W quadratic (12 of the 16 tuples).

## 4. Both residuals rotate: rank-six and rank-four reductions

If both residuals have nonzero skew, the determinant comparison forces them to rotate at different W roots, with each rank exactly two. The skew expansion bounds rank(P-P^T) by six. At rank six both inequalities saturate, putting all three y,z,w lines in N. There are ten distinct required support sites. The actual z-containing cycle cannot have length at least seven (this uses the whole rank budget on at most eight sites). Length five uses rank four and leaves at most four other non-involutory sites, fewer than ten total. Length six uses rank four and allows at most ten total; the other four-cycle makes the non-involutory union precisely the ten required sites. The two extra sites in the six-cycle containing z must belong to the same signed type, because every vector of N has zero sum on each cycle. Their two opposite signs must then occur on the same parity class (even-cycle skew range balances both parity sums), leaving just one z site on that parity. This contradicts z in N. Hence the z cycle is exactly four; the first obstruction of section 2 forces B_1 symmetric, a contradiction.

At rank four the z cycle cannot be an exact four-cycle for the same reason. Therefore it has length five or six and accounts for all non-involutory cycles, so all other motions are involutions. Because q_2 has movement plane span(y,z), the skew part of B_2 has column space contained in

    N + span(y,z) + P^T span(y,z).

In fact expand B_2-B_2^T=(q_2^T-I)P-P^T(q_2-I)+(P-P^T). Its range contains an original W eigenvector with nonzero entries at all four w sites. The subspace N is supported on the sole long cycle; P^T z is supported there as well because the cycle contains all four z sites. Outside the cycle, P^T y can contribute at most two w coordinates. Hence at least two w sites must lie in the long cycle for the range to include a vector nonzero on all four w sites. With all four z sites, its length must be six, and it consists exactly of z4 and two w sites. The other two w sites are preimages of the two y sites. Because these are outside the sole long cycle, their permutations are the two literal transpositions with y. This isolates the ten-site set y,z,w under P, q_1 and q_2; all other motions are involutions and both conjugators act as identity there.

## 5. Exact ten-site local skew exclusion

Use [four-type-path-split-high-filter.js](four-type-path-split-high-filter.js). In order y2,z4,w4, enumerate the six choices of two w sites, the 120 directed six-cycle permutations on the resulting set (fix the first z as cycle origin), and the two bijections pairing the remaining w sites to y. This gives exactly 1,440 permutations for each f=±1. Their actual B_1 and B_2 skew matrices on the ten sites are computed with integer scaling: multiply Q_z,Q_w by two and Q_g by six, so integer multiples of q_1 and q_2^T are used. The permutation convention P e_j=e_(p(j)) gives skew entries q_(i,p(j))-q_(j,p(i)). The required ranks are both two under the assumption that both residuals rotate. Exact BigInt rank elimination in the direct run yielded

    f=-1: 1440 candidates, 0 with both skew ranks two
    f=+1: 1440 candidates, 0 with both skew ranks two.

No eigenvector or additional adjacency filter is required at this final step. There are four reducible unseen W tuples, two for each sign f. The local conjugator matrices depend only on f and the signed support sizes, so this check simultaneously excludes all four. The other twelve were already excluded by conjugacy, symmetry and sections 2–3. Thus the full family of 16 split profiles is impossible.

## 6. Exact scope and audit

The split actions are taken from the previous exact tuple filter and checked by direct multiplication in the unnormalized Gram metric; V and W have genuinely different sizes. The W discriminant is (k-a-f)^2+12, hence a square exactly at the gap ±2 among the retained tuples (four records); the other twelve are irreducible. The original unseen eigenvectors have nonzero z and w components in all 16 cases. Pure-cycle skew support uses both possible balanced sign patterns, and the projection argument for B_1 w is based on the full eigen-equation with a single apex coordinate after extension; it does not assume additional card eigenspaces absent or simple main spectrum. The q_2 compression is computed for a proper rotation, not an involution. Rank-six saturation is justified only when both residual skew ranks are two. Rank-four support of the second residual is obtained without saturation, by the skew expansion and original unseen eigenvector. This is why the final ten-site set is exhaustive even with arbitrary exterior vertices. The exact rank check has no parent graph order parameter. This excludes both-orthogonal-endpoint split profiles in the internal-tiny path; the two remaining full-row tuples and all 48 endpoint-tiny tuples are still open. General Kelly–Ulam remains open.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), earlier paired-card support and conjugator methods, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) low-corank framework (retained proof inaccessible). [Rutz](https://aixiv.online/abs/2612.12018) distinct-response proposal has abstract-only availability in this bounded review; the tiny repeated pair is outside its advertised scope. No independent review, formal verification, or priority conclusion. Retain on research.
