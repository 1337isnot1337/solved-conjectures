# The (3,1) cyclic split has no saturated active four-cycle

31 December 2026. Further restricted result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Under all hypotheses of [the (3,1) line reduction](CORANK-FOUR-RANK-TWO-THREE-ONE-LINE-REDUCTION.md), the opposite active support X_* has size **six or eight**, not ten or twelve. More precisely, for any reverse omission i in the four-site signed line Y, if the actual card permutation has skew rank six, no four-cycle of that permutation can meet X_*. The proof uses paired rational fingerprints, not a bound on graph order. General reconstruction and this branch remain unfinished.

## 1. Notation and saturation

Retain the notation X=supp(p), Z=X_* minus X, q signed on Y=(A,B,C,D)=(L-,L+,H+,H-), R=(zI−A_graph)^(-1), a_v=R_vv, lambda_v=(R1)_v, theta_v=a_v/lambda_v², and R'−R=f q^T+q f^T. Here A_graph is the full adjacency matrix, to distinguish it from the site named A. The cyclic pieces Lp and span(q) are disjoint and sum to the four-dimensional invisible space K. The previous proof yields

    k=lambda_C−lambda_A=lambda_D−lambda_B = z^-2+O(z^-3),
    delta=lambda_B−lambda_A=lambda_D−lambda_C != 0, delta=O(z^-3),
    a_i=A0+B0 lambda_i+C0 lambda_i²  (i in Y),
    C0=−z+O(1).

For each v in X_* define d_v=lambda_v(theta_v−C0). For v in X, d_v=2 p_v f_v/k; for v in Z, d_v=2 s_v f_v/delta for a constant sign s_v in {−1,+1}, by the earlier exterior cycle argument. In both cases d_v=2+O(z^-1). Equivalently a_v=C0 lambda_v²+d_v lambda_v. The forward matching on Y, up to inverse, has order (A,B,C,D) for X and (A,C,B,D) for Z. Let N_1(i),N_2(i) be the neighbor lambda sums in these respective cycles. The first neighbor pair has lambda difference ±k, the second ±delta, and they share exactly one site at each i. Also B0=2+O(z^-1): use the secant on A,C, where a_C−a_A=O(z^-3) and lambda_C−lambda_A=k, and subtract C0(lambda_C+lambda_A). The diagonal formula then implies A0=O(z^-2).

Fix i in Y. Write Q for the reflector negating Lp and let P be an actual card permutation, with B=QP commuting with the old card. As proved previously, the omission is a visible endpoint of every K eigenvector, so B is symmetric, Q P Q=P^T, and rank(P−P^T)<=6. At rank six the identity

    P−P^T=(Q−I)B−B(Q−I)

gives equality of its range with Lp+B Lp: the sum has dimension at most six and contains the actual six-dimensional range. In particular Lp lies in the skew range. If an actual four-cycle meets X_*, that skew range on its coordinates is the opposite-antisymmetric plane. Every vector of Lp, in particular p and the rational vector f, therefore has opposite values at opposite sites. Because each changed site lies on a compressed cycle of length at least three, at least three positions of this actual four-cycle are changed. The opposite-antisymmetry forces all four changed. There is no migration on this cycle; its order or reverse is a genuine paired-point cycle. The following argument excludes it whenever these antisymmetry properties hold, without further assumptions on other P cycles.

## 2. A second quadratic and its common coefficient

Write its cyclic sites as v,w,h,j, with v,h opposite and w,j opposite. Thus (p_h,f_h)=−(p_v,f_v), and similarly for w,j. The two opposite sites are of the same type (X or Z). Their d values coincide, using the explicit formula above and, for Z, the sign choice forced by d=2+O(z^-1).

Let D_uv=(a_u−a_v)/(lambda_u−lambda_v). The exact reverse row equation is

    theta_i L−M = 2 q_i f/lambda_i,

with L_u=lambda_next−lambda_prev and M_u=D_u,next−D_u,prev. Since L and f are opposite-antisymmetric, M is also. Thus D_vw+D_hj=D_wh+D_jv. This is one nonzero linear condition on the four diagonals a: the coefficient of a_v is 1/(lambda_v−lambda_w)−1/(lambda_v−lambda_j), nonzero by distinct lambda. The three independent vectors 1,lambda,lambda² satisfy it. Therefore, for some rational A_c,B_c,C_c on this cycle,

    a_u=A_c+B_c lambda_u+C_c lambda_u².

The exact row equation becomes f=H_i L with H_i=lambda_i(theta_i−C_c)/(2q_i). Compute the symmetric average F=(R+R')/2 using the two paired-line intersections at the old/new points. For forward omission u in X_* these Y points yield

    F_ui=C0 lambda_u lambda_i+B0 lambda_u/2
             +d_u(2 lambda_i−N_t(i))/4,

where t=1 for X and 2 for Z. For reverse omission i the cycle's quadratic gives

    F_iu=C_c lambda_i lambda_u+B_c lambda_i/2
             +D_i(2 lambda_u−N(u))/4,

where D_i=lambda_i(theta_i−C_c) and N(u)=lambda_next+lambda_prev on this reverse cycle. These formulas are the same line-intersection average identities as in [the common-matching exclusion](RANK-TWO-COMMON-MATCHING-EXCLUSION.md). Subtract the equality F_ui=F_iu at opposite u=v,h. Their d values, forward type, and reverse neighbor sums are identical, and their lambda values are distinct, so

    B0 = 2(C_c−C0)lambda_i+D_i
       = a_i/lambda_i+(C_c−2C0)lambda_i.

Substituting the forward quadratic on Y gives

    c := C_c−C0 = −A0/lambda_i² = O(1).

In particular H_i=1/q_i+O(z^-1) is nonzero. This c is common across any such reverse four-cycles for the fixed i, even if their B_c,A_c differ.

Combining the two formulas for the diagonals of each site,

    c lambda_u²+(B_c−d_u)lambda_u+A_c=0.

Since d_v=d_h, subtracting their two equations and using distinct lambda gives d_v=B_c+c(lambda_v+lambda_h); similarly d_w=B_c+c(lambda_w+lambda_j). Substituting back gives A_c=c lambda_v lambda_h=c lambda_w lambda_j. If c!=0, the opposite pair products are equal, and

    d_v−d_w = c(S_1−S_2),

where S_1=lambda_v+lambda_h, S_2=lambda_w+lambda_j. If c=0, then A_c=0 and all four d values equal B_c.

## 3. Pure cycles are impossible

First suppose all four sites have the same type. Put e=k on X and e=delta on Z, and let sigma_u=p_u on X, sigma_u=s_u on Z; these signs are opposite at opposite sites. Then d_u=2 sigma_u f_u/e. Put alpha=lambda_v−lambda_h, beta=lambda_w−lambda_j, so f_v=H_i beta, f_w=−H_i alpha. Define U=sigma_v beta, V=−sigma_w alpha. Then d_v−d_w=2H_i(U−V)/e.

If c!=0, the equal pair products give

    (S_1−S_2)(S_1+S_2)=alpha²−beta²
                       =V²−U²=−(U−V)(U+V).

If U=V then d_v=d_w and c!=0 implies S_1=S_2; equal pair sums and products would make the two unordered pairs of lambda values identical, contrary to distinctness. Thus cancel the nonzero rational U−V, giving

    2H_i/e = −c(U+V)/(S_1+S_2).

The left side has a pole at infinity of order at least two (H_i tends to 1/q_i and e=O(z^-2)), while the right side is O(z^-1), since c=O(1), U,V=O(z^-2) and S_1+S_2=4/z+O(z^-2). Impossible. Hence c=0.

For c=0 the common d values equal B_c, nonzero. The reverse factor f on this cycle is therefore the fixed signed vector sigma times one nonzero rational scalar. Also D_i=B0 from section 2. Comparing the two average formulas now gives B0 N(u)=B_c N_t(i) on the entire cycle, so the two opposite-pair lambda sums agree (B0 is nonzero). The exact cycle-wise paired balance sum_u f_u lambda_u=0 from [the line-intersection equations](RANK-TWO-LINE-INTERSECTION-CYCLES.md) says the sigma-weighted lambda sum vanishes there. Sigma signs are opposite at opposite sites, so this equality together with the opposite pair sum equality forces two lambda values to coincide. Contradiction. Both pure types are excluded.

## 4. Mixed cycles are impossible

Only a mixed cycle remains: v,h in X and w,j in Z, or reverse the names. From f=H_i L and H_i tending to a nonzero sign, the pair difference beta=lambda_w−lambda_j has leading nonzero term of order z^-2, since f_v has leading p_v/z². The other difference alpha=lambda_v−lambda_h=O(z^-3), because f_w=O(z^-3). Thus the two X vertices have the same integer full degree, while the two Z vertices have distinct degrees differing by exactly one. If c!=0, the two opposite-pair lambda products are equal; comparing z^-3 coefficients would make the sum of the degrees on X equal the sum on Z. One sum is even and the other odd, impossible. Hence c=0, and all four d equal B_c, with D_i=B0.

The equality of the two average formulas becomes

    B0 N(u)=B_c N_t(i).

In particular S_Z=(B_c/B0) N_1(i) and S_X=(B_c/B0) N_2(i). The reverse row equation, together with the signed forward expressions for d and f, gives

    lambda_w−lambda_j = q_i p_v k B_c/B0,
    lambda_h−lambda_v = q_i s_w delta B_c/B0.

Each prefactor q_i p_v or q_i s_w is a sign. Since the two neighbors in the forward type-1 cycle have difference ±k, the sum and difference identities identify the two Z lambda values as exactly B_c/B0 times those two forward neighbors' lambda values. Similarly the pair of X lambda values equals B_c/B0 times the values of the two forward type-2 neighbors (whose difference is ±delta). These neighbor pairs share one site of Y, and B_c/B0 is a common nonzero scalar. Thus one X and one Z coordinate have identical full lambda, contradiction. No mixed cycle is possible either.

## 5. Improved support bound

For every reverse omission i, skew rank at most four would permit at most eight sites in the actual long cycles. At skew rank six there are exactly three nonreal eigenvalue pairs across the actual cycles, and no actual four-cycle may meet X_*, by sections 1–4. For length ell>=3 a cycle contributes floor((ell−1)/2) nonreal pairs. With one pair, an active long cycle can now cover at most three sites (length 4 excluded); with two pairs at most six; with three at most eight. Under the full three-pair budget the maximum coverage is nine (three triples or a length-six and a triple). All changed sites must be contained in actual long cycles, even if some unchanged sites migrate. Thus |X_*|<=9; it has even size by the prior line reduction, giving |X_*|<=8. Together with the lower bound six, this excludes the ten- and twelve-site alternatives entirely.

## Prior art and self-audit

Credit [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) for the earlier cyclic-splitting and permutation-spectral finite-core program, whose retained full argument is unavailable. Bounded targeted 31 December search again found this earlier program and the related spectral reconstruction literature, including [The spectral reconstruction problem revisited](https://www.sciencedirect.com/science/article/abs/pii/S0024379525003933), which asks about spectra rather than ordinary deck equality. No verified earlier exact four-cycle obstruction was found; priority remains uncertain. This is a restricted theorem of the ongoing research, not a solution of Kelly–Ulam.

Audit: the actual four-cycle is forced pure in the sense of no unchanged migrations by skew-range saturation and opposite-antisymmetry, but its X/Z types need not be pure. The nonzero linear secant condition really is codimension one, since all four lambdas are distinct, and three polynomial columns are independent. The coefficient c follows from comparing opposite sites with the same forward type and d, leaving no assumed common B_c across different cycles. The infinity estimates use B0=2+O(z^-1) and A0=O(z^-2); H_i is nonzero before any division. For a pure type, cancellation of U−V is made only after proving that equality would give identical pair sums and products. For a mixed type, the parity contradiction uses exact integer degrees, not an assumed degree pattern on the X_* block. The signs in the pair-difference equations can reverse a pair but cannot change its unordered set. The final duplicated value follows from a shared forward neighbor, not an assumption that the actual P preserves Y. Independent review/formal verification unavailable; retain on research.
