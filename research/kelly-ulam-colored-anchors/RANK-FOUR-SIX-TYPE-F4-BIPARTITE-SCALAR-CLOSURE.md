# The complete scalar-pencil branch of the six-type F4 core 6g reconstructs

29 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At ordinary walk corank four and rank-four aligned discrepancy, the scalar-resolvent branch of signed projective core 6g is reconstructible for arbitrary signed blowups and exterior. The preceding odd-size theorem handled the other scalar patterns; here we exclude the remaining all-two pattern by overlapping paired-card reciprocity and positivity of diagonal resolvents. The nonscalar even reflection branch remains open. Self-audited, no independent review, formal verification or priority claim.

## 1. The last scalar pattern and forced actual four-cycles

Use the [6g dichotomy](RANK-FOUR-SIX-TYPE-F4-BIPARTITE-PENCIL.md) and [odd-size reconstruction](RANK-FOUR-SIX-TYPE-F4-BIPARTITE-SCALAR-REDUCTION.md). Let A,A' be aligned ordinary-deck mates, K the common four-dimensional walk-invisible space, D=A'-A of rank four and T=E'-E=D/p for a common monic quadratic p, where E,E' are the full resolvents. Put kappa=1/p. The remaining possibility has six nonempty row types g,k,h,h+g,f,f+k, each of size two, twelve active sites total, with independent signed columns f,h,k,g. The perpendicular shores L=span(f,k), R=span(h,g) have disjoint site supports. The discrepancy D=f odot h-f odot g+k odot g has only cross blocks.

On each shore the three row evaluations are two independent projective lines and their sum; every nonzero shore vector is supported on at least two types. Since each type has two sites, no e_i-e_j belongs to K. Thus all full walk responses lambda_i are distinct, including those of unchanged exterior.

For each active omitted vertex v, the exact changed paired support Y is the union of two opposite-shore types, four sites, by T=D/p. The signed restriction of D_v to any proper nonempty subset of Y cannot lie in K: the space of K vectors supported on Y is the one-dimensional line spanned by D_v, from vanishing at the third opposite type and the whole omitted shore. Compression of any actual card permutation U through unchanged sites therefore gives a single even cycle on Y (summing paired changes yields a signed restriction in K, as in [minimal signed-cycle theorem](RANK-FOUR-SIX-TYPE-F5-CLOSURE.md), section 1). Alternatively four distinct slopes and the even-cycle condition already force a four-cycle.

The [scalar double-conjugator skew bound](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, gives rank(U-U^T)<=4, with K_v={u in K:u_v=0} contained in its skew range at equality. The support union of K_v includes all five other types, ten sites, exceeding the eight-site skew range maximum. Hence rank(U-U^T)<=2. A four-site compressed cycle must be contained in an actual cycle of length at least four; the rank-two bound permits only a four-cycle, exactly on Y, with every other cycle fixed or a transposition.

We need its sign geometry. Write N for the actual two-dimensional skew range on this four-cycle, and pi for restriction to the survivor coordinates. The scalar lemma gives an orthogonal card conjugator q induced by a full map fixing the omitted coordinate, K-perpendicular and ones, and U=q B where B is the symmetric residual commuting orthogonal map fixing the card walk space. For y,z orthogonal to pi K we have q^T y=y and q^T z=z, so <y,U z>=<y,B z>=<z,B y>=<z,U y>. Thus the rank-two alternating form U-U^T vanishes on (pi K)-perpendicular. It is the wedge of an orthonormal basis of N times a nonzero scalar; vanishing there means the two basis projections on (pi K)-perpendicular are dependent, hence N intersects pi K nontrivially.

The space pi K intersect R^Y is exactly span(D_v restricted to Y). Indeed a corresponding full vector of K may only have additional support at v; on its own shore a nonzero vector needs at least two whole types, so that component is zero. The third type on the other shore vanishes, leaving the indicated one-dimensional direction. As N is supported on Y, the preceding nontrivial intersection forces D_v into N. In particular its actual changed signs are opposite at opposite positions of U's four-cycle. This argument follows the rank-two skew compression of the grid theorem, but checks the support intersection for the present bipartite core.

## 2. Both shores have common adjacent degree bands

Each vector of K annihilates all full degree indicators. For completeness, at any matched deletion v let n_d be the number of full-degree-d vertices and a_d(v) its number of full-degree-d neighbors. The card degree-d count is n_d-1_{deg(v)=d}-a_d(v)+a_{d+1}(v). The two graphs' full degrees at matched labels agree, so descending comparison of the actual matched card histograms gives equality of every a_d(v). Therefore D annihilates every degree indicator, and K=range D is perpendicular to each.

On Y the four changed signs consist of two plus and two minus, separately balanced at each full degree. The actual old-to-new four-cycle has the degree transition

    d_i-d_{Ui}=-(s_i+s_{Ui})/2,   s_i=D_vi in {±1}.

If all four degrees were equal the signs would alternate, contradicting opposite signs at opposite positions. Thus there are two degree levels with one of each sign at each; the gap is one because the cycle connects them and every transition has absolute value at most one. We obtain this statement for the union of *every pair* of opposite-shore types, since the six possible omitted types realize every such pair.

On a given shore suppose one type has both its vertices at the same degree d. Each of the other two types must have both vertices at a degree adjacent to d; their pair then either has all equal degrees or levels of gap two, impossible. Hence each type has two distinct levels, and pairing with either other type shows that all three types share the same adjacent levels (the bands on the two shores need not initially be the same). Denote their labels by low and high.

Orient the three signed type indicators on each shore as w_1,w_2,w_3 so its two-dimensional invisible plane is span(w_1-w_3,w_2-w_3). This is possible by negating the mixed type's signed indicator relative to its original sum coordinate. The degree indicator orthogonality just proved implies that the signs of all three indicators at their low sites coincide, and likewise at their high sites. Thus on each shore there are only two possible sign patterns: both degree signs equal (call this the same-sign pattern), or opposite (call this the balanced pattern). These sign patterns are on the oriented indicators, not sign switches on A.

Relabel the three types on each shore by i=1,2,3 so a left type i has zero discrepancy to right type i. Each unchanged type match is unique by the displayed D row structure. For a left omission within type i, its D row is a sign times the fixed signed vector w_j-w_k on the right's other two types j,k (possibly after choosing their order). The same assertion holds for right omissions. This follows either from the exact dyads or from the one-dimensional supported direction and the magnitude-one discrepancy entries. The signs of the omitted two sites may differ; we normalize them in the next step.

## 3. Overlapping four-cycle reciprocity

Let a_i=E_ii=E'_ii and lambda_i=1^T E e_i=1^T E' e_i be the aligned rational diagonal and full walk functions. In this section use v,w for individual sites and i,j for type indices (the functions a_v and lambda_v carry site indices). All lambda functions have leading term 1/z and are mutually distinct. Work over the real rational function field in z.

For each omitted left type i choose the fixed four-site changed signed direction h=w_j-w_k on the right, with the row at v of this type equal to eps_v h, eps_v in {±1}. Put Y_i for this right pair support. At a given v define the paired local coordinates at each w of Y_i by

    s_w=lambda_w/lambda_v,
    t_w=E_vw/a_v,
    r_w=s_w-t_w,
    b_w=a_w/a_v+s_w²-2s_w t_w.

The corresponding primed point uses t'_w=t_w+kappa eps_v h_w/a_v. Both old and new points are on the fixed line b=2s_w r+a_w/a_v-s_w², with distinct slopes at different sites. Through actual U's four-cycle, an old point at a site equals the new point at its successor. When eps_v=+1 label by low/high degree and sign of h. The unique compatible four-cycle is (L-,L+,H+,H-), as in [the rank-two paired reciprocity](RANK-FOUR-F5-SPARSE-LEAF-EXCLUSION.md), section 3: L- must go to L+, H+ to H-, and avoiding two-cycles forces the other edges. For eps_v=-1 the unique direction is its inverse. Thus after reversing the direction when eps_v=-1 the normalized cycle rho_i is the same for both omitted sites of type i. The reverse shore has the analogous normalized cycle sigma_j for each omitted right type j.

For any two distinct sites w,u of Y_i put S_wu=(a_w-a_u)/(lambda_w-lambda_u). Intersection of their fixed lines has abscissa r satisfying

    a_v r=(lambda_v/2)[theta_v(lambda_w+lambda_u)-S_wu],
    theta_v=a_v/lambda_v².

For a site w define L_w=lambda_(rho_i w)-lambda_(rho_i^-1 w) and M_w=S_(w,rho_i w)-S_(w,rho_i^-1 w). Taking the difference of the two intersections corresponding to its old and new points, normalizing by eps_v, gives

    theta_v L_w-M_w=2 kappa h_w/lambda_v.

This is the same intersection identity as in the sparse-leaf reciprocity proof, now used with two omitted vertices in a single type. Their distinct walk responses imply their theta values differ, since otherwise subtraction would give zero equal to a nonzero difference of reciprocals. Subtract to obtain L_w=b_i h_w with b_i nonzero. Then M_w=c_i h_w for a common c_i. Put C_i=c_i/b_i and alpha_i=2 kappa/b_i. The adjusted secants S_wu-C_i(lambda_w+lambda_u) along edges of the normalized cycle are constant, denote their value B_i. Integration around the cycle gives the exact quadratic relations

    a_w=A_i+B_i lambda_w+C_i lambda_w²  (w in Y_i),
    a_v=alpha_i lambda_v+C_i lambda_v²  (v in left type i).

The same procedure for each right omitted type j gives coefficients A'_j,B'_j,C'_j,b'_j,beta_j=2 kappa/b'_j on its changed left pair X_j and its own omitted right type.

We also need the symmetric midpoint resolvent F_E=(E+E')/2. For v in left type i and w in right type j with i!=j, average the two intersection abscissae (the average is the same under inversion of the normalized cycle). Write N_R^i(w)=lambda_(rho_i w)+lambda_(rho_i^-1 w). Inserting the adjusted secants and a_v=alpha_i lambda_v+C_i lambda_v², then using F_E(v,w)=a_v lambda_w/lambda_v-a_v(r_w+r'_w)/2, yields

    F_E(v,w)=C_i lambda_v lambda_w
       +(B_i/2) lambda_v+(alpha_i/4)(2 lambda_w-N_R^i(w)).

In the reverse direction, with N_L^j(v)=lambda_(sigma_j v)+lambda_(sigma_j^-1 v), we have

    F_E(w,v)=C'_j lambda_v lambda_w
       +(B'_j/2) lambda_w+(beta_j/4)(2 lambda_v-N_L^j(v)).

All neighbor sums here depend only on the indicated site and omitted *type*, not on the choice of the actual omitted site in that type. This is why normalization of the actual four-cycle was required.

Symmetry of F_E gives equality of these expressions for both choices of v in left type i and both choices of w in right type j. Take the alternating difference across these four choices. All single-site terms cancel, giving

    (C_i-C'_j)(lambda_v-lambda_v')(lambda_w-lambda_w')=0.

The differences are nonzero, hence C_i=C'_j for every i!=j. The bipartite graph with these six pairs is connected, so all six quadratic coefficients are a single C.

Now any two right pair quadratics share exactly the two sites of a type. Their difference is linear because their quadratic coefficients agree, so it vanishes identically at two distinct lambda functions only when both remaining coefficients agree. Thus there are global A_R,B_R such that a_w=A_R+B_R lambda_w+C lambda_w² throughout the right shore. Similarly there are A_L,B_L on the left. On each omitted left type i the other formula is a_v=alpha_i lambda_v+C lambda_v². Comparing its two distinct lambda values gives A_L=0 and alpha_i=B_L. On each right omitted type gives A_R=0 and beta_j=B_R. In particular both B_L,B_R are nonzero, all b_i coincide, and all b'_j coincide.

## 4. The same-sign pattern is impossible on either shore

On a shore with the same-sign pattern, the signed sum relation w_j-w_k in K implies that the sums of the two lambda values on each type are the same rational function S. Write its low-degree responses as l_1,l_2,l_3; the high-degree responses are S-l_1,S-l_2,S-l_3. They are all distinct full functions.

For the pair j,k the normalized cycle on h=w_j-w_k, after possibly reversing both signs, is (low k,low j,high j,high k). The L_w=b_i h_w relation of section 3, evaluated at low j, gives

    b_i=(S-l_j)-l_k=S-l_j-l_k,

where i is the omitted complementary type on the other shore. Reversing the signs of h reverses the normalized cycle and L_w as well, so b_i is unchanged. As the three b_i must coincide, the three l_i would coincide. This contradicts distinct responses. The same calculation applies on either shore. Hence both shores have the balanced sign pattern.

## 5. Positive diagonal resolvents rule out the balanced remainder

On either balanced shore the signed relation w_j-w_k in K says that high response minus low response has the same value on every type. Call those differences delta_L and delta_R on the left and right; their leading Laurent term is 1/z² because each degree band has gap one. In particular they are nonzero.

For a right pair j,k, after an overall sign reversal if needed, h=w_j-w_k has signs + at low j and high k and - at low k and high j. Its normalized cycle is (low k,low j,high k,high j), alternating types. At low j the L_w relation gives b_i=lambda_high k-lambda_low k=delta_R. Again global sign reversal leaves this coefficient unchanged. The reverse argument gives b'_j=delta_L. Hence

    B_L=2 kappa/delta_R,   B_R=2 kappa/delta_L.

Return to the equality of midpoint resolvents in section 3. With all quadratic coefficients C equal, and intercepts alpha_i=B_L, beta_j=B_R, all terms cancel except

    B_L N_R^i(w)=B_R N_L^j(v).

For distinct i,j, if v is in left type i and w in right type j, let k be the remaining type index. Since the normalized cycles on each balanced pair alternate types, its two neighbors of w are exactly the two sites of right type k, and its two neighbors of v are the two sites of left type k. Denote the corresponding response sums by S_R(k),S_L(k). The displayed equation thus yields, for every k,

    S_R(k)/delta_R=S_L(k)/delta_L.

Together with the common high-minus-low differences, this gives lambda_R=t lambda_L separately at each corresponding low or high site of type k, where the rational function t=delta_R/delta_L has limit one at infinity. From the global diagonal identities,

    a_L=B_L lambda_L+C lambda_L²,
    a_R=B_R lambda_R+C lambda_R²,

and B_R=t B_L, it follows that

    a_R=t² a_L

for every such pair of corresponding sites.

Here is a positivity obstruction valid for any two diagonal resolvent functions of real symmetric matrices. Each is a rational function a(z)=sum_theta c_theta/(z-theta), where c_theta>0 over its visible eigenvalues and sum c_theta=1. It has only real simple poles, all with positive residues, no nonreal zeros (the imaginary part has strict sign opposite to Im z), and every real zero is simple with negative derivative a'(r)=-sum c_theta/(r-theta)²<0. These facts follow immediately from the orthogonal spectral projection expansion.

Suppose two such functions satisfy a_2=t² a_1 with real rational t tending to one at infinity. A nonreal pole of t is impossible because neither a has nonreal zeros or poles. At any real pole r of t of order m>=1, a_2 can have at most a simple pole, so a_1 must have a zero at r and m=1. But the residue of a_2 at r would be (the real leading Laurent coefficient of t)² times a_1'(r), strictly negative. This contradicts positivity of every diagonal-resolvent residue. Thus t has no finite poles, is a polynomial, and its limit one at infinity forces t=1.

Apply this to any corresponding left/right site pair above. We obtain t=1 and their full lambda responses coincide. But all response functions on the twelve-site active support are distinct. Contradiction. This excludes the all-two scalar discrepancy, finishing the complete scalar-pencil branch of 6g.

## 6. Audit and source boundary

The proof uses signed type coordinates from [Stanić's accepted rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), Theorem 4.3 and Figure 1, and the ordinary-deck spectral alignment from the earlier proofs. [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records related low-corank spectral and finite-core routes, full retained proof inaccessible. Direct primary-source searches renewed Dec 29 include [Dufresne et al. 2604.16567](https://arxiv.org/abs/2604.16567), [Oliveira–Thatte 1301.4121](https://arxiv.org/abs/1301.4121) and [Monikandan 2601.00620](https://arxiv.org/abs/2601.00620); no accepted general resolution or exact overlapping-card reciprocity theorem located in bounded review. No priority guarantee.

Audit: the scalar card conjugator and rank-four skew saturation are imported only under their proved scalar/full-rank hypotheses. Rank-two compression uses pi K, not the card invisible space; the support intersection is verified specifically for these six doubled types. Actual four-cycle degree transitions determine normalization without assuming a compressed matching is a graph isomorphism. The overlapping interpolation is over rational functions with distinct responses; the double difference cancels every single-site term because normalized cycles depend on omitted type only. The equality of quadratic coefficients propagates through the connected off-diagonal type relation before concluding global interpolation. Neither the sign-pattern calculation nor the positivity obstruction assumes a simple full graph spectrum. The latter uses positive diagonal spectral weights, negative derivatives at zeros and the rational function's limit at infinity, not a generic coprimality assumption. All exterior vertices remain arbitrary. Only nonscalar all-even reflection in 6g remains open. General corank four and Kelly–Ulam not resolved, no independent review or formal verification; keep on research.
