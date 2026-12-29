# The last six-type F5 core 6j reconstructs

29 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At ordinary walk corank four and rank-four aligned adjacency discrepancy, every mate with the signed projective core 6j is isomorphic to the original graph. Together with [the earlier 6i theorem](RANK-FOUR-SIX-TYPE-F5-ARMS.md), all proper six-type F5 cases are closed, with arbitrary signed blowup sizes and unchanged exterior. This does not resolve general corank four or Kelly–Ulam. Self-audited, no independent review, formal verification or priority claim.

## 1. A general minimal signed-cycle obstruction to repeated points

Use the aligned full diagonal resolvent values a_i and full walk responses lambda_i from the [paired response formulas](RANK-FOUR-F5-SPARSE-LEAF-EXCLUSION.md), section 3. Fix a deleted site v. Suppose its exact changed paired support is Y and the full resolvent difference row on Y is a common nonzero rational coefficient times a signed vector h which is ±1 everywhere on Y and zero off Y. In the paired local coordinates

    s_i=lambda_i/lambda_v,
    t_i=E_vi/a_v,
    r_i=s_i-t_i,
    w_i=a_i/a_v+s_i²-2s_i t_i,

the old and new points at i differ in r by the same nonzero scalar times h_i and in w by twice s_i times that difference. The actual card permutation can be compressed through unchanged sites to give a bijection of Y matching every old point to its successor's new point. It is sufficient that this bijection preserves the paired point values; we do not identify a compressed permutation with a graph isomorphism.

Let sigma be *any* such bijection of Y, not necessarily a compression of an actual card isomorphism. Summing paired differences around each cycle of sigma gives zero signed sum and zero signed lambda sum on that cycle. Laurent expansion shows the signed restriction of h to the cycle belongs to the common full walk-invisible space K. Assume no nonzero proper restriction of h to a subset of Y belongs to K. Then every permissible bijection sigma is a single cycle on Y.

It follows that all old points on Y are mutually distinct, and likewise all new points are mutually distinct. Indeed if two different sites i,j have identical old points, swap their two successors under any permissible sigma. The resulting bijection still preserves all matched point values, yet exchanging successors of two vertices of a single cycle splits it into two nonempty cycles. Each would give a nonzero proper restriction of h in K, contradiction. Identical new points are treated by swapping predecessors. This stronger statement depends only on the one-coefficient row and the minimal signed restriction property. It does not require distinct lambda slopes, a bound on the invisible card multiplicities, or a new actual graph isomorphism. In particular it removes the special four-cycle restriction from the previous repeated-point obstruction.

## 2. Exclude the tiny-arm branches of 6j

Use the exact six-type 6j coordinates from the [previous theorem](RANK-FOUR-SIX-TYPE-F5-ARMS.md):

    h-k, h-g, h, h+g, h+k, f.

The independent signed columns f,h,k,g are pairwise perpendicular and span K of dimension four. The aligned adjacencies A,A' satisfy

    D=A'-A=f odot h+k odot g,
    E'-E=f odot h/p+k odot g/q,

with monic real quadratics p,q, each with distinct real roots. Both orthogonal coordinate planes are invariant and switch by reflection. The previous theorem handled p=q explicitly and proved that f of size two reconstructs. Otherwise

    X=supp f, J=supp k, Z=supp g,
    |X|=4, |J|,|Z| in {2,4}.

The pure h type is nonempty and h supports all J,Z and the pure h sites. At any f omission, the exact paired support is Y=supp h with scalar coefficient ±1/p. As established in the previous theorem, no nonzero proper signed restriction of h to Y lies in K: write it in coordinates alpha f+beta h+gamma k+delta g. The f evaluation forces alpha=0; pure h makes beta either zero or one; the ratios beta±gamma and beta±delta at the opposite mixed pairs must each be zero or one. Hence gamma=delta=0, and beta=1 for any nonzero restriction.

Suppose |J|=2. Its two sites have opposite k entries, equal h entries, and no g or f entries. Their difference vector is along k, so their projections on K-perpendicular coincide and their full lambda values coincide. Their diagonal full resolvent values coincide, because the invariant f,h and k,g plane contributions respectively have equal h projections and opposite k projections with equal magnitude. For any f omission v, E_vi equals E_vj on the two J sites: their difference vector is along k, perpendicular to the f,h plane that contains the invisible component of E e_v. Thus their paired old points are identical. Both lie in Y and are changed, contradicting section 1. The same argument with k,g interchanged excludes |Z|=2. This argument applies also at a scalar pencil since the invariant plane splitting was separately proved there. It also provides a shorter proof of the previous tiny-arm 6i exclusion.

The only remaining 6j possibility therefore has |X|=|J|=|Z|=4. From the preceding cycle bound the pure h type has exactly two sites, H=|supp h|=10, and p,q have disjoint roots. The previous all-large-arm argument shows that every actual deletion in J or Z has two mixed four-cycles on X and the opposite arm and an involutory complementary restriction. There are no repeated full responses in this branch.

## 3. A common extension in the remaining all-large-arm case

Write u_f,u_k,u_g for the signed degree contrasts on X,J,Z: -1 at the lower full degree, +1 at the higher, zero elsewhere. Each support has one site of each sign of its corresponding signed column at each of its two adjacent degrees. The full degree bands coincide because every mixed restriction exchanges the relevant supports. The degree equations of [mixed-arm synchronization](RANK-FOUR-F5-ARM-SYNCHRONIZATION.md), sections 1 and 4, apply to these forced eight-site restrictions; they did not require a pure type for this degree argument. With (U w)_{Ui}=w_i for an actual old-to-new permutation U_v, at v in J,

    U_v g=k_v u_f,    U_v f=h_v u_g,
    U_v² g=-g,       U_v² f=-f,

on the surviving vertices. At v in Z interchange k,g. The midpoint acts as scalars r_f,r_h,r_k,r_g on f,h,k,g. In particular

    A g=r_g g-2k,    A k=r_k k-2g,
    A' g=r_g g+2k,   A' k=r_k k+2g.

The actual mixed restrictions give induced isomorphisms A[Z]→A'[X]=A[X] and A[J]→A[X]. Since A[Z]g=r_g g and A[J]k=r_k k, u_f is an eigenvector of A[X] with both eigenvalues, and r_g=r_k=r.

We adapt only the incident-column portion of [the common extension lemma](RANK-FOUR-F5-COMMON-VERTEX-EXTENSION.md), giving its proof here so that the absence of both pure arm types causes no hidden hypothesis. For v in J, zero extend the three-site column c_v=k_v U_v k_{-v} at v. Transporting the card equation A_v g=r g-2 k_{-v} yields

    A' u_f=r u_f-2c_v.

The full row at v holds as well, since the v row of A' on X is (1+h_v f)/2, orthogonal to u_f. The corresponding calculation for v in Z gives c_v=g_v U_v g_{-v} and the same full identity. Thus a single column c works for all eight omissions. It has three nonzero ±1 entries, is supported outside X union Z from the J-arm restrictions and outside X union J from the Z-arm restrictions. Consequently C=supp c is disjoint from X,J,Z. Since u_f is perpendicular to K (balanced sign and degree contrasts on X, disjoint from the other three columns), the common main space contains u_f, A'u_f and c. In particular A c=A' c.

Define the common real column

    b=r c-2u_f-A c.

At v in J let a_v^old, a_v^new be the old and new adjacency columns from v restricted to its survivors (not the diagonal resolvent values). Restriction of the invariant equation for k gives

    A_v k_{-v}=r k_{-v}-2g-k_v a_v^old.

Applying k_v U_v and using c_v=0 at its omitted coordinate yields

    b_{-v}=U_v a_v^old.

For the reverse isomorphism use the corresponding primed equation with +2g, and U_v^T g=-k_v u_f, which follows from U_v²g=-g. Also U_v^T k_{-v}=U_v k_{-v}, because the surviving J sites are on the involutory collar of X union Z. This gives

    b_{-v}=U_v^T a_v^new.

Both identities hold at every v in Z with k,g exchanged. In particular b is binary (two distinct omitted sites suffice to check every coordinate), and b is perpendicular to K by its defining formula.

Adjoin one site o with common neighborhood column b and zero diagonal to A,A', giving the simple adjacencies L,L'. Lift old columns by zero at o. For each v in J union Z extend U_v to P_v swapping v,o. This is a full graph isomorphism from L to L': on old survivors use the actual card permutation, and on old incident v edges use U_v a_v^old=b_{-v}. On old incident o edges use U_v b_{-v}=U_v² a_v^old=a_v^new. The last equality is exact because the square negates f and the opposite arm column separately on the changed eight sites, hence complements their two checkerboard rows; on the leftover collar the square is the identity and the incident row is unchanged. The edge vo is preserved. No claim of full-deck equivalence of L,L' is needed.

Let t=c+e_o and T_0=C union {o}. At v in J the permutation P_v sends g to k_v u_f, f to h_v u_g and k to k_v t. The square fixes k since all surviving J coordinates lie on the involutory collar and v,o are swapped. Thus P_v t=k_v k as well. Accordingly P_v exchanges X with Z and J with T_0. At v in Z it exchanges X with J and Z with T_0, with analogous signed identities. These assertions follow directly from the transported columns with nonempty support; no classification of the automorphism group is needed.

## 4. The p-space dimension contradiction without pure arms

In L,L' the lifted old invisible K remains invariant and orthogonal to extended ones, since b perpendicular to K. The two extensions coincide on lifted K-perpendicular because their difference is the old D, lifted with a zero row and column at o. Since p,q have disjoint roots, their invisible spectral space M_p at the two p roots is common: it is the direct sum of the old plane span(f,h) with their common invisible spectral subspace at those roots inside lifted K-perpendicular.

For each p root theta, the invisible theta-eigenspace in either extension has dimension at most two. Its intersection with x_o=0 consists exactly of the lifted full invisible theta-eigenspace of A or A', which is one-dimensional. Restriction proves one inclusion because the last coordinate is zero and the vector is perpendicular to extended ones; conversely an old invisible eigenvector lifts because b annihilates K. One extra coordinate can increase dimension by at most one. Thus dim M_p<=4. This is the [extension dimension lemma](RANK-FOUR-F5-RECONSTRUCTION.md), section 2, here in its disjoint-root form. We do not need an added q-plane or a corank lower bound for the auxiliary graph.

Every P_v sends M_p to itself because it conjugates L to L' and fixes extended ones. It follows from the identities above that f,h,u_g,u_k belong to M_p. Choose v in J and w in Z. The automorphism B=P_v^{-1}P_w of L preserves M_p and maps X onto T_0 (P_w sends X onto J, P_v exchanges J and T_0). Therefore

    f, u_g, u_k, Bf

are independent vectors in M_p with disjoint four-site supports X,Z,J,T_0. They exhaust its dimension bound.

But h also belongs to M_p and h_o=0. Since Bf is nonzero on all four sites of T_0 including o, its coefficient in any expression for h in this basis must be zero. The other three columns vanish outside X,Z,J. This is impossible since the pure h type is nonempty and lies outside those three supports. This is the appropriate replacement for the maximal-F5 contradiction that used the pure k/g sites: here it uses the pure h type and the new vertex coordinate instead. Hence the all-large-arm case is impossible. All possibilities for 6j now reconstruct or are excluded.

## 5. Audit, attribution and boundary

The minimal-cycle proof explicitly allows arbitrary bijections that match paired values; it does not claim a modified point matching gives a card isomorphism. Its invariant follows by summing a common scalar difference and applies to each new cycle. The repeated-point check uses full invariant plane decomposition rather than inferring equality of diagonal functions from repeated walk rows. The all-large-arm extension uses only actual card permutations, with correct transpose sign on the two four-cycle skew planes and involutory collar outside them. Binary b is proved from the actual incident columns. The p-space dimension uses the disjoint roots restriction already established for 6j, and the basis contradiction checks the new vertex coordinate; it does not assert that h vanishes on any k/g site or use the maximal F5 assumption of pure k/g types. No restriction on the exterior or full graph order.

The template classification comes from [Stanić, accepted manuscript 2026, Theorem 4.3, Figure 1](https://doi.org/10.26493/1855-3974.3666.43a); the [ProofAtlas record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) documents prior low-corank spectral and finite-core approaches, whose retained full argument remains unavailable. Renewed direct primary-source queries Dec 29 found [Farrugia 2612.33579](https://arxiv.org/abs/2612.33579) (walk-matrix corank two, not ordinary deck) and [Nguyen 2612.09407](https://arxiv.org/abs/2612.09407) (random-walk-colour observations, different deck), plus the general open status in [Monikandan 2601.00620](https://arxiv.org/abs/2601.00620). No exact earlier 6j theorem located; no priority guarantee or independent review. The other six-type branches, smaller cores, rank-two corank-four discrepancy and unrestricted Kelly–Ulam remain open. Keep on research.
