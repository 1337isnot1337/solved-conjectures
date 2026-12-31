# Entire both-mixed signed path excluded by two-way endpoint pairing

31 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This closes the remaining eight mixed nonadjacent-large split-pencil tuples with one reducible endpoint quadratic. Together with the [irreducible-pair closure](RANK-FOUR-PATH-MIXED-ENDPOINTS-IRREDUCIBLE-CLOSURE.md), [nonzero endpoint cross-response exclusion](RANK-FOUR-PATH-MIXED-ENDPOINTS.md), and [adjacent-large mixed closure](RANK-FOUR-PATH-SHORE-BOUND.md), it excludes the entire both-mixed size profile of the connected four-type signed path at walk corank four and aligned rank-four discrepancy. The all-four profile is also [closed](RANK-FOUR-PATH-ALLFOUR-ENDPOINT-CLOSURE.md). Only the mixed-versus-all-four size profiles remain for the connected path; the disconnected rectangles and rank-two discrepancy also remain. Arbitrary exterior and graph order.

## 1. Same endpoint pairing statement for a reducible unseen pencil

Use the notation and results in the [irreducible-pair closure](RANK-FOUR-PATH-MIXED-ENDPOINTS-IRREDUCIBLE-CLOSURE.md), sections 1–2. Large indicators x,w have four sites each, tiny y,z have two; W=span(w,g), g=y+eps z, is the orthogonal invariant cyclic plane not seen at an x omission v. The two ordinary four-site types have two signed-balanced adjacent degree bands. From the [exterior-partner result](RANK-FOUR-PATH-MIXED-ENDPOINTS-EXTERIOR.md), the x–w block is constant on opposite cycle pairs, so any opposite-sign w pair of different full-degree bands has unequal card degrees at every x omission. Both tiny pairs also have unequal card degrees at any x omission, because the omitted x site has an edge to precisely one of each tiny pair, and the two sites of a tiny pair have equal full degree.

Realign the tiny z transposition in the new parent at v, giving Q_w A Q_w. The two rank-one conjugators are q_1=Q_w and q_2=Q_g, with q_2 q_1=Q_W commuting with the old adjacency. All paired card fingerprints are unchanged pointwise by the realignment, because the invisible cross resolvent from x to w vanishes. Hence every cycle of an actual card isomorphism P consists of equal paired fingerprints, including equal card degrees.

For B_i=q_i P, the apex bound confines the skew parts to the two unseen simple W roots; each possible rotating invisible card eigenspace has dimension two and contains the respective original unseen eigenvector. At each such two-dimensional eigenspace the two B_i determinants have opposite signs because B_2=Q_W B_1. Thus at most one residual rotates there. If at least one residual is symmetric, sections 1–2 of the irreducible proof apply without change from the point where residual symmetry was established. In detail, skew(P) has rank at most two. Rank two would saturate the movement line of that residual into the skew range, giving an actual four-cycle on the w four sites or on the four tiny sites. Either is impossible by the unequal card degree facts and the unchanged fingerprints. At rank zero, P is involutory. By commuting with the corresponding rank-one reflection and the residual's scalar action on the invariant W, it sends w to σw and g to -σg; the case σ=+1 requires two intersections of distinct full y and z paired-point lines, and is impossible. Therefore σ=-1 and P pairs w sites by opposite signs within their full degree bands. This supplies the same unchanged-pair identities whether or not the unseen quadratic is irreducible.

We now treat the only missing alternative, in which both residuals have nonzero skew. By the complementary determinant rule there must be one distinct two-dimensional invisible card eigenspace with rotation for each residual, and each residual skew rank is two. If the quadratic is irreducible this is already impossible by rational conjugacy, so assume reducible. In the split-pencil profiles this happens exactly when k=a-eps: both diagonal entries of the W matrix are equal, since the discriminant 16 plus the diagonal gap squared can only be square at gap zero. Its two original orthogonal eigenvectors are proportional to w+g and w-g. They have equal norms and neither vanishes on any w,y,z type. Denote the normalized eigenvectors by phi_1, phi_2, ordered so that B_1 rotates at the first unseen root, and B_2 at the second. In that order q_1 maps phi_1 to -phi_2, phi_2 to -phi_1.

## 2. Two complementary residual rotations force rank four

Let psi_1, psi_2 be unit vectors in the respective two-dimensional invisible card eigenspaces perpendicular to the original normalized unseen eigenvectors. The four vectors phi_1,phi_2,psi_1,psi_2 are an orthonormal basis of a four-dimensional subspace U. They are mutually orthogonal across distinct eigenvalues, and q_1 fixes both psi_i since they are perpendicular to W. Thus U is invariant under q_1, B_1 and P. Outside U, q_1 is identity and B_1 symmetric by the apex bound.

In the ordered orthonormal basis (phi_1,phi_2,psi_1,psi_2), the B_1 blocks on the two unseen eigenspaces (in orders phi_1,psi_1 and phi_2,psi_2) have the forms

    [ c  -s ]     [ u   v ]
    [ s   c ],    [ v  -u ],

with c^2+s^2=u^2+v^2=1. Here s is nonzero because B_1 rotates at the first root, and v is nonzero because Q_W B_1 rotates at the second root (Q_W negates phi_2 and fixes psi_2). The first block is a nontrivial orientation-preserving rotation; the second must have negative determinant because its partner B_2 rotates there. These are all orthogonal two-dimensional forms; no choice of angle is omitted.

Since P=q_1 B_1 and q_1 swaps the phi directions with negative signs while fixing the psi directions, its skew part restricted to U has upper-triangular entries

    S_12=c-u, S_13=-s, S_14=-v,
    S_23=s,   S_24=-v, S_34=0.

Its Pfaffian is

    S_12 S_34 - S_13 S_24 + S_14 S_23 = -2 s v != 0.

Hence the rank of P-P^T is four on U. This also agrees with the global rank upper bound four from either rank-one conjugator and rank-two residual. In particular rank zero or two cannot occur in the two-rotating-residual branch for the reducible pencil.

## 3. Saturation and unchanged fingerprints pair each degree band

At rank four both rank inequalities are equalities:

    P-P^T=(q_i-I) B_i - B_i^T(q_i-I) + (B_i-B_i^T).

Thus both movement lines w and g are in N=range(P-P^T). Their disjoint supports have sizes four and four (the second is y union z), requiring at least eight sites in the non-involutory cycle union. Rank four allows at most eight, with equality only for two four-cycles. Therefore the union is exactly these eight sites, on two four-cycles, and N is the direct sum of their quarter-turn skew planes. Each vector of N has opposite entries at opposite positions on each cycle.

Neither cycle can consist purely of w: two w sites of different full-degree bands in opposite normalized cycle positions have different card degrees at v, yet all sites of any actual isomorphism cycle have the same unchanged fingerprint. Likewise a pure g-support cycle is impossible because the two y sites have different card degrees. Thus both cycles are mixed. Since w and g belong to N and are nonzero on all their own support, each cycle must contain two w sites at opposite positions with opposite w signs, and two g sites at opposite positions with opposite g signs. A w pair of opposite signs in different full-degree bands cannot have equal card degree, because it is an opposite normalized cycle pair with equal omitted incidence. Consequently the two w sites in each actual cycle must comprise exactly one of the two full-degree bands. Both fixed w pairs therefore have identical card fingerprints at the omitted x site.

This proves the desired pairing statement for every x omission, including all actual permutations in the two-rotating-residual case. Exchange shores for the reverse statement. Across all sixteen split-pencil tuples, each endpoint's unseen quadratic is either irreducible (the previous theorem) or reducible (the present one). In all cases every x omission gives identical card fingerprints on both w bands, and every w omission gives the same on both x bands.

## 4. Complete mixed-endpoint exclusion

The [two-way unchanged-pair reciprocity](RANK-FOUR-PATH-MIXED-ENDPOINTS-IRREDUCIBLE-CLOSURE.md), section 3, depends only on these two pairing statements, not on irreducibility itself. For clarity, choose an x band pair p,q and a w band pair i,j. Let the old full rational resolvent entries be E_vi, full diagonal a_i, full ones response lambda_i, with D_ij=(a_i-a_j)/(lambda_i-lambda_j). Distinct four-site full responses ensure all these divisions are legal. Equality of the old card paired points gives

    E_vi+E_vj=lambda_v D_ij,
    E_vi-E_vj=(a_v/lambda_v)(lambda_i-lambda_j).

Using both directions and symmetry of E, subtraction yields D_ij=a_i/lambda_i+a_j/lambda_j, and hence a_i/lambda_i^2=a_j/lambda_j^2. Likewise a_p/lambda_p^2=a_q/lambda_q^2. Summing the four cross entries in either direction now equates these two common values, since lambda_i+lambda_j and lambda_p+lambda_q have nonzero leading coefficient. The two pairs were arbitrary, so all eight large sites have identical a_i/lambda_i^2. But this function has expansion t-2 deg(i)+O(1/t), contradicting two distinct full-degree bands on each large endpoint.

This excludes the entire zero-cross-response mixed endpoint case, and hence with the previously excluded nonzero branch and adjacent-large case the complete both-mixed path profile.

## 5. Audit and exact boundary

The new rank-four Pfaffian computation specifically uses equal diagonal coefficients of the reducible W pencil, guaranteeing that q_1 swaps the two normalized unseen eigenvectors with minus signs. The other basis vectors are orthogonal to W even if an unseen root has a main card multiplicity, since the calculation takes place in the invisible card eigenspace only and the two roots are distinct. Both residual skew ranks are exactly two under the non-symmetric hypothesis, as the complementary determinant comparison applies separately at each unseen root. The support argument uses the full four sites of g, not just one tiny type. There are two exact four-cycles only at saturation; the mixed-cycle sign restrictions follow from skew-range membership and disjoint supports, not from assuming a prescribed permutation. All fingerprint comparisons are pointwise unchanged at high omissions in the realigned pair. The final reciprocity uses only the common unchanged-pair criterion and same old E, so no field-conjugacy claim is applied to the reducible roots. These arguments cover arbitrary exterior and graph order.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the earlier campaign's paired-card, conjugator and apex arguments, and the [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) low-corank framework (underlying proof inaccessible). The [Rutz distinct-response proposal](https://aixiv.online/abs/2612.12018) does not advertise the repeated tiny pair case; full manuscript unavailable through bounded direct review, no priority or correctness claim. This is written self-audit, not independent review or formal verification. The unrestricted Kelly–Ulam conjecture and general walk-corank-four theorem remain open. Keep on research.
