# The three-root branch of 5b reconstructs

31 December 2026. Uniform ordinary-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), common walk corank four, aligned rank-four discrepancy of proper connected signed core F4:01246 (5b). The three-distinct-invisible-root branch reconstructs. Together with the earlier scalar exclusion, only the four-simple-root cut template remains for 5b. No constraint on graph order or exterior. Written self-audit, no independent review, formal verification or priority claim.

## 1. Exact gap and leaf identities

Use the [5b cut reduction](RANK-FOUR-F4-5B-SPECTRAL-CUT-REDUCTION.md). Write A,A' for the aligned binary adjacencies, K for the common invisible space, and a,b,c,d,e for their signed indicator columns on disjoint nonempty types. Write A_0,B_0,C_0,D_0,E_0 for their positive sizes (in the equations below abbreviate these five integers by m,n,p,q,l). Thus K is the coefficient hyperplane x_a+x_b+x_c+x_d=0, with e coefficient unrestricted. Since K annihilates ones, the signed sums of the four circuit types are all the same integer S, and e is balanced; l is even, and m,n,p,q all have the same parity.

The doubled invisible root is rho; the two simple integer roots alpha,beta have old eigenvectors in the respective directions

    phi=(x,-x,y,-y,0), psi=(u,v,-u,-v,-v).

All four amplitudes are nonzero; the new directions flip the ab and ac pairs respectively. Orthogonality before and after flipping gives

    m x u + q y v=0, n x v+p y u=0.

Scale x=v=1 and put r=u/v, t=y/x. Then

    t=-m r/q, r²=nq/(mp).

Let Phi=||phi||², Psi=||psi||² with these unnormalized directions. The weighted simple projection differences of the cut reduction give

    alpha-rho=Phi/(2t), beta-rho=-Psi/(2r).
    2r(alpha-rho)=-(n+q+nq/m+nq/p),
    2r(beta-rho)=-(n+q+nq/m+nq/p+l).

Consequently beta-alpha=-l/(2r). In particular r is rational, nonzero, since the roots are distinct integers. The action on the pure leaf is exactly

    A e = rho e + l/(2r) [r(a-c)+(b-d-e)].

Every signed neighbor sum against the balanced l-site leaf has absolute value at most l/2; at a b site the displayed coefficient has magnitude l/(2|r|). Hence |r|>=1. No assumption on leaf size or induced leaf graph is needed.

## 2. A rank-two card conjugator at every circuit omission

The old and new simple planes have zero intersection: the union of their two bases spans the four independent dyad factors a-b,c-d,a-c,b-d-e. Indeed the first three are a basis of the circuit hyperplane and the last has nonzero e coordinate. At any circuit site both simple roots are visible, and the doubled root is visible also. Otherwise equality of the aligned diagonal invisible spectral weights implies its projection is zero in both graphs, putting the nonzero projected coordinate P_K e_w in the intersection of the old and new simple planes.

For a circuit omission w, orient each primed unit eigenvector to agree at w with its old counterpart. The two nonzero differences are multiples of the two columns in the following table, according to the omitted type:

| Type | Two difference directions |
|---|---|
| a | c-d, b-d-e |
| b | c-d, a-c |
| c | a-b, b-d-e |
| d | a-b, a-c |

For each row they are independent; let V denote their span. By the [equal-Gram rotation argument](RANK-FOUR-SIX-TYPE-F4-6F-EXCEPTIONAL-ROTATION-CLOSURE.md), the projections of the old and new orthonormal pairs to V have equal Gram matrices, and are bases of V (subtract any simultaneous vanishing relation to see this). Thus there is an orthogonal map on V taking one pair to the other, extended by identity on V-perpendicular. It conjugates the full A to A', fixes ones and the omitted coordinate, and has rank exactly two away from identity with image V. It takes the doubled spaces by orthogonal complementation. All invisible roots visible at w, the apex bound makes every invisible eigenspace of the old survivor card at most one-dimensional. Therefore the actual survivor permutation U equals the restriction of this conjugator times a symmetric commuting regular orthogonal residual.

As in the cited rotation argument, rank(U-U^T)<=4, and at equality its image contains V on survivor coordinates. At most eight sites lie on cycles of length greater than two; at rank at most two at most four. Every changed site with individually unique full walk response belongs to such a cycle, by the earlier paired-point fixed-line argument. The exact column of the resolvent difference at a matched omission has support equal to the union of the two listed difference directions: its two simple-pole residues are nonzero multiples of these directions. Different simple poles cannot cancel identically. In particular at a/c omissions every other circuit type and e changes; at b/d every other circuit type changes but not e.

No site of a circuit type of size at least two can have a repeated full response: a difference of two standard basis vectors in K that is nonzero on a circuit type must be nonzero on that whole type and on some other circuit type, requiring at least three sites. Nor can a site of e of size at least four repeat, since any K vector nonzero there is supported on the entire leaf there. We will only count these guaranteed unique sites. If at least five such sites change, skew rank must equal four and saturation puts the whole V in its skew image. Thus the entire support union of the relevant table row, including possibly repeated sites, then has size at most eight. This does not require separate signed restrictions of the two rational residues to each permutation cycle.

## 3. Exhaustive size reduction

If the circuit sizes are even, every one is at least two and individually unique. At an a or c omission the other three circuit types supply at least six unique changed sites. If l>=4 the leaf supplies at least four more, impossible. Thus l=2. Saturation at a and c gives respectively n+p+q+2<=8 and m+n+q+2<=8; each circuit size is therefore exactly two.

Otherwise all circuit sizes are odd. If l>=6, any a or c omission gives at least six unique leaf sites and saturation requires a support of at least l+3>=9, impossible. So l=2 or 4.

If some circuit size is at least five, take an a or c omission outside its type. The at least five unique changed sites imply saturation, but the support including that type, two other types and e has size >=5+1+1+2=9. Thus all odd circuit sizes are one or three.

If at least two of the circuit sizes are three and some a or c omission leaves at least two such types, six unique sites change and total support >=3+3+1+2=9, impossible. The sole two-or-more-large situation not covered is m=p=3,n=q=1. But r²=nq/(mp)=1/9 violates |r|>=1. Exactly one size three would instead give r²=3 or 1/3, contrary to rational r. All odd circuit sizes are therefore one.

These reductions leave only (m,n,p,q;l)=(2,2,2,2;2) or (1,1,1,1;2 or 4). In both cases r=±1, t=-r.

## 4. The all-two profile is impossible

The leaf e consists of two opposite-sign sites; the induced leaf edge flag has signed eigenvalue p_e in {0,-1}. From the leaf identity at e, rho-r=p_e. On vectors supported on the circuit satisfying coefficient sum zero, the circuit restriction of A in coefficient coordinates is

    rho I - r(phi_c phi_c^T + psi_c psi_c^T),
    phi_c=(1,-1,-r,r), psi_c=(r,1,-r,-1).

This follows by projecting the exact spectral decomposition on those coordinates: alpha-rho=-4r, beta-rho=-5r; each circuit inner product weights its coordinates by two, and the norms of the full unnormalized vectors are 8 and 10.

Negate all signed indicators together if needed to have common signed sum S in {0,2}; this does not change D, K or the displayed coefficient matrices. Choose a positive a site. Its signed neighbor-sum row B on the four circuit types must agree with the displayed matrix row at a on the coefficient hyperplane, hence differ by a constant across all four entries. The actual b entry equals S/2-1 because D_ab=+1 forces old adjacency exactly for opposite signs; the actual c entry equals S/2+1 because D_ac=-1 forces old adjacency exactly for equal signs. Their model row entries are r-1 and r+1, respectively. The common shift is S/2-r. The diagonal signed neighbor sum is thus

    B_aa=rho-2r+S/2-r=p_e+S/2-2r.

For S=0 the true B_aa belongs to {0,-1}; the displayed value is <=-2 if r=+1 or >=1 if r=-1. For S=2 the true B_aa belongs to {0,1}; the displayed value is <=-1 if r=+1 or >=2 if r=-1. Contradiction in all cases.

## 5. The all-singleton profile has a literal isomorphism

The four circuit signs coincide because their signed sums coincide; normalize them all positive. Any exterior column (outside all five types) has identical entries on the four circuit sites because A preserves K and every circuit difference such as a-b belongs to K. The exterior adjacency is unchanged in A'. The old circuit graph has edges ac,bd, and no ab,cd. The two unchanged pairs ad,bc have binary flags. The circuit block of A preserves the zero-sum hyperplane, since A maps K into K. Its symmetry therefore makes the four row sums equal, forcing both flags to be the same T in {0,1}.

The old phi_c and psi_c are eigenvectors of this circuit block at the same eigenvalue rho-2r. Indeed the old full phi is an eigenvector at alpha=rho-2r, while the circuit part of the projection decomposition on psi_c has eigenvalue rho+(beta-rho)4/(4+l)=rho-2r. For r=+1 the two eigenvalues computed directly on the circuit graph are T-1 and -1-T, so T=0. For r=-1 the two are 1-T and -1+T, so T=1.

At the four old circuit sites the signed neighbor sums against e are respectively l/2, r l/2, -l/2, -r l/2. Since e is balanced, these are extreme sums: the site attaches to all leaf vertices of the indicated sign and none of the others. In A' only the a and c leaf incidences are reversed, by D_ae=-1,D_ce=+1. Thus the new sign profile is the old profile with a,c signs reversed. The old matching ac,bd becomes ab,cd; the two T edges are unchanged.

If r=+1,T=0, map old a to new b, old b to new c, old c to new a, old d to new d. This preserves the leaf sign profiles and maps old matching to new matching exactly. If r=-1,T=1, map old a to new c, old b to new a, old c to new b, old d to new d. The four old edges ac,bd,ad,bc map to cb,ad,cd,ab exactly, the four new edges. Again the leaf profiles agree. In each case fix every other vertex, including all of e and the exterior. The exterior columns are identical at the four sites, and all edges outside the circuit are unchanged. The indicated permutation is consequently an actual full graph isomorphism.

## 6. Audit and scope

The rank-two conjugator uses equal projected Gram matrices and independent differences; it does not assume a rational or symmetric orthogonal conjugator. Repeated responses are only discounted where necessary, not excluded globally. Support saturation uses the two-dimensional image and the bound on actual permutation cycles, not an unjustified separation of rational response identities with different poles. Parity follows directly from K annihilating ones; the leaf signed neighbor bound is for actual binary adjacency. The two profile arguments use a row functional modulo the circuit relation and a literal permutation, respectively. No finite bound on the exterior is used.

The entire three-root 5b branch reconstructs. Its four-simple-root template remains unresolved, as does nonscalar 5c, smaller/disconnected cores, rank-two discrepancies and general Kelly–Ulam.

Credit [Stanić's rank-four signed classification](https://doi.org/10.26493/1855-3974.3666.43a) and [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488) for rooted generalized cospectrality. Renewed direct primary-source search Dec 31 found [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) advertising a distinct-full-walk-response proof, still without accessible full text in this review, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) prior low-corank routes, retained proof inaccessible. Possible overlap, no priority or full validity judgment. No independent mathematical review; keep on research.
