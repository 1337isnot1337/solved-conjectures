# Entire four-type connected signed path excluded

31 December 2026. Restricted ordinary vertex-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The endpoint-tiny versus eight profile of the connected four-type signed path at walk corank four and rank-four aligned discrepancy is impossible. This closes all 48 of its necessary coefficient tuples. With the [internal-tiny closure](RANK-FOUR-PATH-INTERNAL-TINY-CLOSURE.md), [both-mixed closure](RANK-FOUR-PATH-MIXED-ENDPOINTS-FINAL-CLOSURE.md) and [all-four closure](RANK-FOUR-PATH-ALLFOUR-ENDPOINT-CLOSURE.md), this excludes the entire connected four-type path. The disconnected two-rectangle rank-four discrepancy and rank-two discrepancy at walk corank four remain, as does general Kelly–Ulam. Arbitrary graph order and exterior.

## 1. Input and 44 low-internal tuples

Use [the reverse profile filter](RANK-FOUR-PATH-MIXED-EIGHT-REVERSE-FILTER.md). Denote source internal y of size four, source endpoint x of size two, opposite internal z and endpoint w of size four each. In sign convention D=y odot (z+w)+x odot z, the retained 48 coefficient tuples all have four distinct invisible roots and both rational cross entries nonzero at every direction. In 44 tuples the number b(y) of unseen simple roots is one, while the tiny x direction has b(x)<=1. The four remaining tuples have b-array (2,0,0,0).

At a y omission in the 44 tuples use q=Q_z Q_w and actual P; B=qP orthogonal commuting with the old card and fixing its walk space. The eight opposite sites all change with unique full response. As in [the internal-tiny final proof](RANK-FOUR-PATH-INTERNAL-TINY-CLOSURE.md), rank(skew P)=4 or 6. At rank four exactly two four-cycles occupy the eight opposite sites and B is symmetric because any nonzero residual skew would contain an unseen original eigenvector with nonzero x projection, outside those cycles.

At rank six the skew-range saturation places z,w and the unseen original eigenvector phi in the skew range, whose x projection is nonzero by invertible cross coupling and whose omitted y coordinate is zero. Thus x itself also belongs to that range. The signed support consists of ten sites, z4,w4,x2. The 3+4+4 reduction and skew-square test from the internal-tiny proof apply with the two-site signed direction now x. In particular the only rank-six local motion domain is a triangle with one passive site and two opposite-signed same-type sites, plus two four-cycles each with two same-type opposite-sign antipodal pairs. There are 480 exact motions, of which 192 have residual skew rank at most two. Necessarily K_s² phi is a nonzero multiple of phi for the integer-scaled skew residual K_s.

The [endpoint-tiny final verifier](four-type-path-endpoint-tiny-final.js) recovers phi in unnormalized coordinates (0,phi_x,phi_z,phi_w) by taking the cross product of two independent rows of A_K,A_K²,A_K³ evaluated on the omitted y direction and restricted to the three remaining coordinates. The cross product is nonzero and the code checks it annihilates all three rows. This gives the unique unseen original eigenline; the code checks its nonzero source and target projections. All 44 tuples have zero survivors of the 192-motion skew-square test. Thus y's omissions all qualify for symmetric exact-two-four-cycle motions. The x omissions already qualify (b<=1, other source type four, full rational row). Applying the exact paired-column table to both qualified types, using the six possible ordered neutral x–w incidence configurations for a tiny endpoint, leaves zero configurations in every one of the 44 tuples. The direct exact verifier therefore closes all 44 low-internal tuples.

## 2. The four high-internal tuples

The exact remaining coefficient pairs (L,R) are

    ((-1,1,2,-1),(-1,1,1,0)),
    ((-1,-1,-2,0),(0,-1,-1,-1)),
    ((0,1,2,-1),(-1,1,1,0)),
    ((0,-1,-2,0),(0,-1,-1,-1)).

In each case let beta=L_12=±1, so L_21=2 beta. The direction y sees exactly two distinct simple invisible roots, hence its cyclic subspace is the invariant plane

    V=span(y,s), s=z+w-beta x,

because A y=a y-2s. Its orthogonal complement W in K is the other two-dimensional invariant plane, with two distinct simple roots, both unseen at a y omission.

At any y omission literally transpose the tiny x in the new parent, preserving this actual matched card. The resulting partner is Q_y A Q_y. Two card conjugators fixing the omitted site and ones vector are

    q_1=Q_s,
    q_2=Q_E,  E=span(x,z,w)=span(s) orthogonal direct sum W.

Indeed Q_s A Q_s=Q_y A Q_y since Q_V commutes with A; negating W also commutes with A. Their movement dimensions are one and three. The residuals B_i=q_i P for a genuine old-to-new P are orthogonal commuting with the old card and fixing its walk space. Their relative product negates W and fixes its complement. By the same unseen-eigenspace apex and determinant argument used for the other high endpoint cases,

    rank(skew B_1)+rank(skew B_2)<=4,
    rank(skew P)<=2+rank(skew B_1)<=6.

At this realigned y omission the exact resolvent discrepancy is a nonzero scalar times s. This follows from the two-dimensional cyclic plane and the nonzero off-diagonal coupling (all other invariant directions unchanged). Each of the three signed types z,w,x is either wholly included in an actual P cycle or wholly absent from it. To see this, the paired second-coordinate identity summed around any actual cycle gives sum_(i in cycle) s_i lambda_i=0, where lambda_i is the full ones-resolvent response. By Laurent expansion the restricted signed vector is in K. Since the four type indicators are disjoint and form its basis, any restriction of s, which has nonzero coefficient on each of z,w,x, contains each entire type or none. This is the signed-cycle restriction in [the earlier high-support argument](RANK-FOUR-F4-LEAF-FOUR-SITE-BOUND.md), section 2. All eight large opposite sites have unique full responses and change, so skew rank is four or six.

## 3. Both large opposite types must be pure four-cycles, with their lines in the skew planes

At rank four the eight changed large sites exhaust the non-involutory cycles as exactly two four-cycles. By the whole-type cycle property these are pure z and pure w cycles. If B_1 skew rank were at most two, the rank-four equality for q_1 would force s into N=range(skew P), impossible since its nonzero x component lies outside those eight sites. Thus B_1 skew rank is four, and B_2 is symmetric by the complementary determinant bound. On the opposite eight-site block, B_2=Q_z Q_w P is symmetric. The rank-four skew expansion on this block saturates its rank-two reflection, so z,w each belong to the corresponding quarter-turn skew plane.

At rank six the rank-one expansion with B_1 forces B_1 skew rank four and B_2 symmetric. Equality places s and both original unseen W eigenvectors into N, hence all of E and all ten sites x,z,w. The two whole large types cannot share a single cycle, because an eight-cycle consumes the whole rank-six budget and cannot also include the two required x sites. With distinct cycles containing z and w, a five-plus-four union is too small and any larger lengths exceed the rank budget except six-plus-four. At six-plus-four the six-cycle consists of one whole large type and both x sites. Its skew plane sum on each parity class must vanish separately for each signed direction. The two x signs must be on the same parity, leaving exactly one large-type signed site in that parity, contradiction. The only possibility is thus two pure opposite four-cycles and a cycle of length three or four involving the x sites. Because both z,w belong to N, their lines lie in the respective quarter-turn skew planes.

In either remaining rank case B_2 is symmetric, P preserves the separate z and w coordinate blocks with actual pure quarter-turns, and z,w belong to their respective skew planes.

## 4. A full-walk-space projection obstruction excludes the last four tuples

Put v_0=z-w, a nonzero vector in W: it is perpendicular to y and to s because the two large signed types have equal norms and x is disjoint. By section 3, P z and P w are supported respectively on z and w, perpendicular to their own signed lines and hence to all of K. Because q_2 negates only E contained in K, it fixes these two images. It follows that

    B_2 v_0=P z-P w

is nonzero and belongs to the full old walk space M=K-perp (under extension by zero at the omitted y site).

Let theta_1,theta_2 be the two distinct unseen original W roots and phi_1,phi_2 normalized original eigenvectors spanning W. Write v_0=gamma_1 phi_1+gamma_2 phi_2; at least one coefficient is nonzero. The card residual B_2 commutes with the old card and fixes its walk space, so the B_2 images of the restricted phi_i are invisible card eigenvectors at theta_i. Extend each by zero at the omitted site v and denote it eta_i. For some alpha_i in R,

    (A-theta_i I) eta_i = alpha_i e_v.

Project onto V, whose two simple eigenvalues differ from both theta_i, to obtain

    proj_V eta_i = alpha_i (A|V-theta_i I)^(-1) u,
    u=proj_V e_v.

Here u is a nonzero multiple of y, cyclic on V because its adjacency image has nonzero s component. In the eigenbasis of V, u has two nonzero entries. The two vectors (A|V-theta_i I)^(-1)u are linearly independent: with distinct V eigenvalues and distinct theta_i their two component ratios differ. Since B_2 v_0 belongs to M, its V projection vanishes, so gamma_i alpha_i=0 for each i. Whenever gamma_i is nonzero we obtain alpha_i=0. Then eta_i is a full invisible eigenvector at theta_i (zero extension remains orthogonal to ones), necessarily in W by the original K spectrum. Therefore the full extension of B_2 v_0 belongs to W, contradicting its nonzero membership in M.

This is an exact contradiction regardless of which coefficients gamma_i vanish, and without assuming that all full or card main eigenvalues are simple. It excludes all four high-internal tuples.

## 5. Scope and audit

The direct verifier covers every one of the 48 exact input tuples (44 low-internal, four high-internal). The rank-six local test for the low branch uses the exact unseen eigenvector and arbitrary exterior; the final six incidence patterns allow the inactive block and unknown neutral exterior counts. The high branch uses a rational rank-one realigned conjugator only after the two-root cyclic plane is established; Q_E is a separate rank-three conjugator and the determinant comparison is only at the two unseen simple roots. Whole-type cycle restrictions follow from the full rational paired point sums, and saturation puts the signed lines into the actual skew range before any parity test is applied. The two-wheel projection obstruction in section 4 uses only zero-extension at one omitted coordinate, invariance of W,V and actual pure cycles. If v_0 lies in just one original eigenline the same argument still forces its image to be in W, with the zero coefficient discarded. No exterior assumption or finite parent graph-order bound enters the theorem.

Together with the other size orientations and the uniform type size bound, the entire connected four-type path of the proper signed rank-four classification is excluded. The disconnected rectangles and rank-two discrepancy are not covered. This is not a general corank-four or unrestricted Kelly–Ulam proof.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a) signed rank-four classification, [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the earlier campaign paired-card and apex skew framework, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank work (underlying proof inaccessible). [Rutz](https://aixiv.online/abs/2612.12018) proposes the distinct-walk-sequence theorem (abstract available, full text inaccessible here), whose advertised scope does not include the tiny repeated pair. No priority or correctness claim concerning other proposals. Written self-audit and directly executed exact local arithmetic only, not independently reviewed or formally verified. Keep on research.
