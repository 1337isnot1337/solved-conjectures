# The shared-root seven-type grid branch is impossible

29 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This closes the entire shared-root nonscalar branch of the final seven-type signed tensor-grid class 7f at full ordinary walk corank four and rank-four aligned adjacency difference. Both ten-active-site arrays from [the grid-pencil reduction](RANK-FOUR-SEVEN-GRID-PENCIL.md) are ruled out by symbolic arguments, including the repeated-response array. Arbitrary exterior is permitted. The disjoint mixed-root branch and general conjecture remain open. Written self-audit only, no independent review, formal verification or priority claim.

## 1. Normalization and spectrum

Use the coordinates and conclusions of the grid-pencil reduction, after its invertible tensor coordinate change if needed so that

    D=f odot g-h odot k,  T=f odot g/p-h odot k/q,

where odot denotes the symmetric dyad and p,q share an extremal doubled invisible eigenvalue mu. They have distinct simple other roots, on the same side of mu. The signed size array is

    [a b x; c 0 w; y z 0].

The columns f,g are perpendicular, and h,k are perpendicular. Their respective squared norms are F=a+x+y,G=w+z,H=b+x+z,J=c+y+w. Cross products are f·h=x,f·k=y,g·h=z,g·k=w. The positive spectral gaps are L1,L2 as in that reduction.

We may assume the two simple roots exceed mu. In the other case replace (A,A') by (complement A', complement A). The deck hypothesis and the same alignment are preserved, the all-ones invisible space is unchanged, and the aligned difference remains D because complement negates the difference and we also exchange the parents. On K the complement sends A to -I-A. Thus the doubled root is now below both simple roots, and the primed spectral vectors become the unprimed vectors with the required signs. Equivalently this operation preserves the diagonal R=0 resolvent-pencil form with the new monic quadratics. All signed row sizes are unchanged.

As established by the rank-one residue formulas, the simple eigenvector directions of A,A' may be written

    u1=f-r g, u1'=f+r g,
    u2=h+s k, u2'=h-s k,

where r=sqrt(xy/(zw)), s=sqrt(xz/(yw)). The squared norms of paired vectors agree, and u1,u2 are orthogonal, as are the primed pair. Therefore on K the complete operator A is

    A|K=mu I + L1 P_u1 + L2 P_u2,

where P_u is the orthogonal projector onto its nonzero vector. All other directions in K have eigenvalue mu. The same applies to A' with primed vectors. The two arrays from the preceding reduction are

    I:  [2 2 1; 2 0 1; 1 1 0], gaps (3,4);
    II: [2 1 1; 1 0 2; 1 2 0], gaps (5,4).

No restriction on the exterior of the ten active sites is made.

## 2. Array II contradicts signed neighbor sums

In array II all four norms squared F,G,H,J equal four, x=y=1,z=w=2. The two simple eigenvectors can be scaled to u=2f-g and v=h+k. Their respective squared norms are twenty and eight. The projector formula on K gives

    A|K=mu I + u u^T/4 + v v^T/2.

On applying this to the signed columns and using the exact Gram products, we get the full coordinate equations

    Af=(mu+4)f-2g+h+k,
    Ag=-2f+(mu+1)g+2h+2k,
    Ah=(mu+2)h+2k,
    Ak=(mu+2)k+2h.

All columns vanish on the exterior. A balanced signed column with four entries of absolute value one has two positives and two negatives. At a site in its support, the signed neighbor sum divided by the site's own sign is an integer between -2 and 1 (zero diagonal excludes the site itself). At a pure f site this gives mu+4 in [-2,1]; at f+h it gives mu+5<=1. At a pure h site it gives mu+2>=-2. Hence mu=-4 (the first bound is compatible but not needed for equality).

Let b be the unique pure h site, whose h sign is epsilon. Since (Ah)_b=-2 epsilon, it is adjacent to both opposite-sign h sites and to no same-sign h site. Since (Ag)_b=2 epsilon, and b is outside the four-site balanced g support, it is adjacent to both same-sign g sites and to no opposite-sign g site. Every site of type h+g has h and g the same sign. No such site can consequently have sign epsilon: it would be required adjacent by the g equation and nonadjacent by the h equation. Thus the two h+g sites both have sign -epsilon.

The same argument at the unique pure k site, with its k sign eta, forces both k+g sites to have sign -eta. Since g is balanced and its whole support consists of these two pairs, eta=-epsilon. In particular the k+g sites all have one sign and the h+g sites all have its negative.

At any k+g site i and h+g site j the discrepancy is D_ij=-k_i h_j=1 by these opposite signs. Thus A_ij=0 for every such pair. All g entries opposite to g_i are precisely the two h+g sites; the i row has no neighbors among them. Its signed g-neighbor sum (Ag)_i/g_i is therefore nonnegative. But the equation for Ag with mu=-4, f_i=h_i=0 and k_i=g_i gives exactly -1. Contradiction. Array II is excluded.

## 3. Array I: remove the sparse switch by a literal transposition

Now F=H=J=4,G=2 and all x,y,z,w equal one. The g support consists of the two mixed singleton sites k+g and h+g, whose g signs are opposite. Thus its sign reflection Q_g is literally their transposition and fixes every other label. Here r=s=1, so the unprimed simple directions are f-g,h+k, and the primed simple directions f+g,h-k.

Because g·f=0, Q_g sends f+g to f-g. Since g·h=g·k=1, it fixes h-k. It preserves K and is identity on K-perpendicular. Consequently after relabeling the second graph by this actual transposition,

    A''=Q_g A' Q_g,
    A''-A=-h odot k,
    E''-E=-(h odot k)/q.

Indeed the first simple projector is now identical to that of A, whereas the q-simple projector remains the switch from h+k to h-k. The common doubled spectral projector is their orthogonal complement on K. The resolvent formula follows from the corresponding rank-one projector differences at the q-simple root and the common doubled root, or directly from the preceding R=0 decomposition and projection formulas. On K-perpendicular nothing changes. The full diagonal and ones responses of A and A'' coincide because this resolvent difference has zero diagonal and annihilates ones.

The original alignment is retained at all omitted vertices except the two transposed g sites. No matching at those two labels is assumed. In the realigned switch let X=supp(-k) and Y=supp h, with columns k_1=-k and g_1=h, respectively. These are disjoint four-site balanced signed supports. The difference and resolvent difference now read

    A''-A=k_1 odot g_1,
    E''-E=k_1 odot g_1/q.

The two transposed sites lie one in X and one in Y. Thus three original matched deletions on each support remain aligned. Write X0,Y0 for these retained three-site sets. The only possible repeated full response pair in the whole graph is the two g-support sites (the original g), and these are in different supports. All full responses within either X or Y, and hence within their retained subsets, are distinct.

A reflection negating either k_1 or g_1 conjugates A to A'' on the full space: the simple p direction f-g is perpendicular to both, while the simple q direction h+k is carried to h-k up to sign, and the doubled eigenspace is their complement on K. To establish the degree bands, use the omitted f+k site in X0 and f+h site in Y0. At each of these original old-card omissions all three distinct invisible eigenspaces have nonzero coordinate projection, including the doubled eigenspace by the equal-diagonal rank-four residue test in the grid-pencil reduction. The two simple evaluations are nonzero because each site has one nonzero coordinate from f,g and one from h,k. Thus the old card has simple invisible eigenspaces by apex zero-extension. The reflection on the opposite switched column fixes the omission and has movement rank one. Exactly the argument of [the sparse-leaf exclusion](RANK-FOUR-F5-SPARSE-LEAF-EXCLUSION.md), section 2, gives an actual four-cycle on the entire opposite support, with opposite signs at opposite positions. Its full degrees consist of one positive and one negative signed site at each of two adjacent levels. Applying this at the two named omissions establishes the degree band on both X and Y.

For every retained omission in X0, the changed paired support is exactly Y and its full response lines are distinct. Compressing the actual matched card permutation gives a single even four-cycle on Y. The local-degree equality and adjacent degree band uniquely determine this cycle for positive omitted k_1 sign, and its inverse for negative sign. Denote the common normalized cycle by rho. Symmetrically there is a fixed normalized cycle sigma on X for every retained omission in Y0. This is precisely section 3 of the sparse-leaf proof: it uses only the common scalar switch difference, distinct slopes on the changed support, local degree matching and the two adjacent degree levels. It does not require any card isomorphism at the two missing labels.

## 4. Reciprocity requires only three retained omissions on either side

We prove the slight strengthening of the sparse-leaf reciprocity step needed here. Use its full diagonal functions a_i, full ones responses lambda_i, and fixed local lines. Set kappa=1/q and theta_v=a_v/lambda_v². For distinct opposite-support response values write the secant D_ij=(a_i-a_j)/(lambda_i-lambda_j), unrelated to the adjacency discrepancy letter.

The intersection equation from section 4 of that proof applies to every retained v in X0 and every i in Y:

    theta_v (lambda_rho(i)-lambda_rho^-1(i))
       -(D_(i,rho(i))-D_(i,rho^-1(i)))
       =2 kappa g_1(i)/lambda_v.

It comes from the old and new local points lying at the intersections of consecutive fixed lines; normalization by the omitted sign replaces an inverse cycle by the same rho. Crucially there is no assumption about omissions in X minus X0.

Choose two distinct retained sites v,v' in X0. Since their response functions differ, the displayed equation first forces their theta values different. Subtracting gives lambda_rho(i)-lambda_rho^-1(i)=b_0 g_1(i) with b_0 a nonzero rational function independent of i. Substituting gives D_(i,rho(i))-D_(i,rho^-1(i))=c_0 g_1(i) with c_0 constant across i. Set C=c_0/b_0 and B_X=2kappa/b_0 (nonzero). Then the adjusted edge secants D_ij-C(lambda_i+lambda_j) are constant around the connected cycle rho, say B_Y, and integration around it yields

    a_i=A_Y+B_Y lambda_i+C lambda_i²     for all i in Y,
    a_v=B_X lambda_v+C lambda_v²         for v in X0.

Repeat the identical argument with two retained sites of Y0 and the normalized cycle sigma. With symbols distinguished by primes this gives

    a_v=A_X+B'_X lambda_v+C' lambda_v²    for all v in X,
    a_i=B'_Y lambda_i+C' lambda_i²        for i in Y0,

with B'_Y nonzero. Compare the two expressions at the three distinct rational function response values of X0. A quadratic polynomial over the real rational function field with three distinct roots is identically zero. Thus A_X=0, B'_X=B_X, C'=C. Comparing similarly at the three distinct responses of Y0 gives A_Y=0 and B_Y=B'_Y, the latter nonzero.

We have now recovered the full quadratic relations on all four sites of each support, despite the missing omission on each. The average-entry formula in the sparse-leaf proof, derived by averaging the two fixed-line intersections at a matched deletion, applies on each retained cross pair v in X0, i in Y0. Set N_Y(i)=lambda_rho(i)+lambda_rho^-1(i) and N_X(v)=lambda_sigma(v)+lambda_sigma^-1(v). The two directions for the same midpoint resolvent entry yield

    F_vi=C lambda_v lambda_i+(B_Y lambda_v)/2
            +(B_X/4)(2lambda_i-N_Y(i)),
    F_iv=C lambda_i lambda_v+(B_X lambda_i)/2
            +(B_Y/4)(2lambda_v-N_X(v)).

Here F is the midpoint of E and E'', not an adjacency midpoint. To see the coefficient in the second formula explicitly, the reverse adjusted secants are B_X and the reverse row coefficient lambda_i(theta_i-C) equals B_Y by the recovered quadratic relation on Y. Similar substitution gives the first formula. Symmetry F_vi=F_iv now implies

    B_Y N_X(v)=B_X N_Y(i).

Fix one i of Y0. Since B_Y!=0, N_X(v) is constant across the three retained v. In a four-cycle the neighbor-sum function is constant on each opposite pair. Three of the four sites meet both pairs, so N_X is constant on the entire support X. This gives equality of the two opposite-pair sums of lambda.

Also the signed sum sum_(v in X) k_1(v) lambda_v=0, because k_1 belongs to the all-ones invisible space. The degree-determined four-cycle has opposite signs at opposite positions, so this signed relation imposes equality of the other two pair sums (each containing one member from each opposite pair). Together the two equalities force equality of two distinct response values. For instance with cyclic signs ++-- they give lambda_1+lambda_3=lambda_2+lambda_4 and lambda_1+lambda_2=lambda_3+lambda_4, hence lambda_2=lambda_3. The alternative cyclic signs are obtained by rotation or reversal. This contradicts distinct responses within X.

The three-retained-omission reciprocity argument is thus sufficient. Array I is excluded.

## 5. Scope and audit

Both remaining shared-root arrays are impossible. The scalar branch was already excluded; **only the disjoint mixed-root branch of 7f remains open**. This is not a full corank-four or Kelly–Ulam resolution.

Audit: the complement-and-exchange normalization preserves the actual matched ordinary deck, K, D and row-type signs. The spectral projector expansion uses the unique doubled eigenspace complement to the two simple orthogonal eigenlines. Array II's signed neighbor bound is exact for balanced four-site columns; all necessary entries are on the support and exterior terms vanish. In array I the transposition is a permutation, not an abstract rotation. It undoes the p-simple projector while fixing the q-primed vector because the two g cross products agree; no separate component deck equality is assumed. Exactly three kept labels on each disjoint support are used. The degree-band argument is valid at the two named mixed sites whose old-card invisible eigenspaces are simple. All four slopes within a changed support are distinct even though a repeat crosses supports. The reciprocity proof compares polynomials over a field, not evaluated values at one spectral parameter; three distinct rational function values force identical quadratic coefficients. Only the retained cross pairs are needed to force the opposite-pair sum relation. No numerical order search or finite graph bound is used here. A preliminary exact row enumeration was useful in discovery, but the proof above is independent of it.

Signed core classification belongs to [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), Theorem 4.3 and Figure 1. [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records earlier low-corank spectral methods and open finite-core obligations, whose retained full proof is inaccessible. Fresh direct primary-source and registry searches on Dec 29 found no accepted general reconstruction resolution or exact prior shared-root exclusion. Farrugia's [walk-matrix corank-two theorem](https://arxiv.org/abs/2612.33579) concerns a different input. Wang's [claimed general proof metadata](https://explore.openaire.eu/search/publication?pid=10.5281%2Fzenodo.19642359) remains inaccessible in full, so no validity/priority assertion. No independent review/formalization; keep on research.
