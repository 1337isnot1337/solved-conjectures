# A scalar-or-three-root pencil dichotomy for the proper six-type core 6f

30 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For the proper connected six-type signed discrepancy 6f (F4:012467 in the [ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md)) at common ordinary walk corank four and discrepancy rank four, the exact diagonal resolvent constraints force either a scalar quadratic pencil and an orthogonal reflection, or a particular nonscalar pencil with exactly three integer invisible eigenvalues, the doubled one extremal. All other possible nonscalar pencils, including four simple invisible roots, are excluded. The result holds for arbitrary signed multiplicities and exterior. **Neither the scalar nor the remaining three-root branch is yet excluded as a pair of ordinary-deck mates.** Direct self-audit only, no independent review or priority claim.

## 1. Six signed types and the polynomial inverse

Use the exact [F4 representation and inverse-pencil identity](RANK-FOUR-F4-F5-PENCILS.md), and the common ordinary-deck alignment previously established. Let A,A' be aligned deck mates, K the four-dimensional common invisible space, D=A'-A of rank four, and T(z)=(zI-A')^{-1}-(zI-A)^{-1}. D and T are supported on K, T has zero diagonal, and T=z^{-2}D+O(z^{-3}). Every pole of T is real and simple. The restrictions of A,A' to K are isospectral.

In the ordered f,h,k,g column basis the six projective row types are

    g, k, h-k, h+g, f, f+k.

Every site in a type has the indicated evaluation or its negative. The six unsigned positive multiplicities will be denoted

    a=|g|_type, b=|k|_type, m=|h-k|_type,
    n=|h+g|_type, e=|f|_type, j=|f+k|_type.

These count entire types, not supports of sums. The Gram identities include

    f²=e+j, g²=a+n, h²=m+n, k²=b+m+j,
    f·k=j, h·g=n, h·k=-m,
    f·g=f·h=k·g=0.

The discrepancy is D=f odot h-f odot g+k odot g, where x odot y=x y^T+y x^T.

Write T=Z H Z^T in the f,h,k,g signed column matrix Z, which is injective on its four coordinates. The zero diagonal conditions on the six row types force

    H = [ 0 U 0 V ;
          U E E/2 -E/2 ;
          0 E/2 0 W ;
          V -E/2 W 0 ].

Here U,W lead with z^{-2}, V with -z^{-2}, and E=O(z^{-3}). Reorder the basis to (f,k,h,g). Then H has blocks

    H = [ 0 B ; B^T C ],
    B = [ U V ; E/2 W ],
    C = E [ 1 -1/2 ; -1/2 0 ].

Because D has full rank, this is invertible over the rational function field; the coefficient inverse is polynomial of degree at most two by the resolvent identity T=E' D E on K (E,E' here the full resolvents, not the scalar coefficient). In particular, setting

    P=B^{-1}=[p r; c q],      d=det P=pq-rc,

the polynomials p,q,r are monic quadratics and c has degree at most one. This follows from the leading cross block [[1,-1],[0,1]] z^{-2}. We have

    B=(1/d)[q -r; -c p],       C=(c/d)[-2 1; 1 0].

The remaining nonzero inverse block is -P^T C P. Its two diagonal entries are 2c p(p-c)/d and 2c r(r-q)/d; therefore

    d divides c p(p-c),       d divides c r(r-q).

These divisibilities are exact polynomial identities (the constants two are immaterial). They need no unproved restriction on Gram multiplicities or spectrum.

Also det H=d^{-2}, since the upper-left block is zero of size two. Every root of d is therefore a pole of H and is real. Its multiplicity is at most two because every entry of H has only simple poles. A double root forces a rank-four residue (the coefficient of order four in det H is nonzero), so the corresponding invisible eigenvalue has multiplicity at least two. Since d is monic of degree four, and every other root has a nonzero residue of the difference of eigenprojections, the total dimension of K forces multiplicities of invisible eigenvalues to equal those of d. At a simple root the residue has rank two if nonzero (trace zero and difference of rank-one projections).

## 2. If c=0, the pencil is scalar and the midpoint reflects

When c is identically zero, H is the old triangular F4 pencil:

    T=f odot h/p+k odot g/q-r (f odot g)/(p q).

The monic quadratics p,q each have two distinct real roots by simple poles in their individual exchange coefficients. If p!=q, take a p-only root and a q-only root. Both have multiplicity one by the preceding determinant argument. Their residues are nonzero multiples of

    f odot (h+u g),       g odot (k+v f)

for some real u,v. The two factors in each dyad are perpendicular.

We use the elementary projection fact from the F4 pencil file: if a nonzero difference of rank-one orthogonal projections is a multiple of x odot y with x,y perpendicular, the respective unit eigenvectors are a_0 x+b_0 y and a_0 x-b_0 y, up to global signs; both coefficients are nonzero. Indeed the difference has rank two and range span(x,y), so both unit vectors lie there. The two diagonal coefficients within that perpendicular pair agree in magnitude and the off-diagonal changes sign.

Apply this to the two exclusive roots. Add the old and new orthogonality identities for their unit vectors. The result is a nonzero multiple of (h+u g)·(k+v f)=h·k=-m, impossible. Thus p=q, and the no-double-pole condition forces r=p. This gives T=D/p and the two distinct invisible roots theta,eta each of multiplicity two.

For any scalar-pencil case let F=(A+A')/2 on K and F_0=F-(theta+eta)I/2. The common quadratic identity for both restrictions gives

    F_0 D+D F_0=0,       F_0²+D²/4=(theta-eta)² I/4.

In particular the spectrum of D is symmetric. For a D eigenvalue lambda of absolute value strictly below |theta-eta|, F_0 maps its eigenspace isomorphically to the -lambda eigenspace, because F_0² is the strictly positive scalar ((theta-eta)²-lambda²)/4 there. The possible two extreme values ±|theta-eta| have equal multiplicities by trace D=0 after the other eigenvalues cancel in pairs. Therefore tr D³=0. This does not assert that D² is scalar.

The only signed triangles in the six-type discrepancy graph are (g,h-k,f) with positive sign product and (h-k,h+g,f+k) with negative sign product. Every type blowup is signed by its vertex evaluations; those switching signs cancel around a triangle. The trace gives

    tr D³=6 m(a e-n j)=0,

so a e=n j.

Let L=span(f,g), and R its orthogonal complement in K. Put c_0=n/(a+n), d_0=j/(e+j), h_0=h-c_0 g, k_0=k-d_0 f. Then h_0,k_0 span R. The relation a e=n j is exactly c_0+d_0=1, so

    D=f odot h_0+k_0 odot g

is pure cross with invertible L/R coupling. The midpoint F sends g into L: at the pure k and h-k evaluations every g-support entry of the midpoint is 1/2 (these are changed blocks), so Fg vanishes at both types because g is perpendicular to ones. Since Fg belongs to K, the pure k and h-k evaluations span the h,k row directions, and Fg is in span(f,g). Thus the cross block Y of F from R to L has rank at most one, because the f,g basis of L is perpendicular and only Ff can have a cross component. Write the cross block of D from R to L as X in orthonormal bases. The L-by-L block of the anticommutator gives Y X^T+X Y^T=0, so Y X^T is skew-symmetric of rank at most one; a real skew-symmetric matrix has even rank, hence Y X^T=0. Invertibility of X gives Y=0. Therefore F preserves L and R, and the orthogonal reflection negating L and fixing R and K-perpendicular conjugates A to A'. This reflection is not automatically a vertex permutation and the two orthogonal planes need not have disjoint coordinate supports.

## 3. Nonzero c: two possible residue shapes away from its zero

Suppose c is not identically zero. At a root alpha of d with c(alpha)!=0, the two divisibilities in section 1 and pq=rc imply one of two mutually exclusive alternatives for P evaluated there:

    type A: p=r=0;
    type B: p=c, r=q.

Indeed p(p-c)=0. If p=0, rc=0 yields r=0. If p=c, q=r. Conversely these conditions also satisfy the other diagonal divisibility. Every such root is simple because the coefficient E=-2c/d would otherwise have a multiple pole. Thus its eigenprojection difference is rank two.

Write l=h-g. At a type A root the residue is a nonzero scalar multiple of

    h odot Z_A,        Z_A=q f-c(k+h-g).

At a type B root it is a nonzero scalar multiple of

    l odot Z_B,        Z_B=q f-c(k+h).

Here p,r,c,q are evaluated at that root. These identities follow by substituting the adjugate formula for B and C. Both pairs are perpendicular, since h·(k+h-g)=0 and l·(k+h)=0, and f is perpendicular to h,l. The coefficients c at these roots are nonzero, and the factors are independent (as can also be seen in the independent column basis). We can therefore apply the rank-one projection fact above.

## 4. Exclude r!=q completely

If r!=q, the polynomial r-q is nonzero of degree at most one. There are at most two type A roots (common zeros of p,r) and at most one type B root (zero of r-q). Hence at least one root of d is a zero of c. Since c has degree at most one and is nonzero, this forces c linear with a unique zero rho.

If rho is a double root of d, all four polynomials p,q,r,c vanish there, otherwise an entry of H would have a double pole. In particular r-q vanishes there and cannot have another root. The two remaining roots of d, both away from rho, would both be type A; p would then have three distinct roots counting rho. Impossible. If rho were not a root of d, all four would have to be among the at most three types A/B, also impossible. Therefore rho is a simple root and there are precisely two type A roots alpha,beta and one type B root. The two distinct common zeros of monic quadratics p,r give p=r; then d=p(q-c). At rho we have p(rho)!=0 and q(rho)=c(rho)=0. Its residue, up to a nonzero scalar, is g odot (k-f), a perpendicular pair.

At each type A root i=alpha,beta, write its old and new unit eigenvectors as

    A_i h+B_i Z_i,       A_i h-B_i Z_i,
    Z_i=q_i f-c_i(k+h-g),

and the old and new vectors at rho as M g+N(k-f), M g-N(k-f). All displayed coefficients are nonzero. Subtract the old and new orthogonality equations between root i and rho. The two cross inner products are h·(k-f)=-m and Z_i·g=c_i a, hence

    A_i/(B_i c_i)=(M/N) a/m = constant K_0.

It follows that the two old eigenvectors at alpha,beta lie in the two-dimensional span of f and K_0 h-k-h+g. They are independent because their roots are distinct; this span must be exactly their eigenvector plane and contains f. Since both are perpendicular to the old vector at rho, f is perpendicular to it. But f·g=0 and f·(k-f)=-e!=0, so its pairing is -N e!=0. Contradiction. This excludes r!=q, without needing any condition on the third simple residue at its type B root.

## 5. With r=q, only the common-double-root exceptional case survives

Now d=q(p-c). The quadratic q has two distinct roots: a double root away from the zero of c gives a multiple pole in E; a double root at its zero either has p nonzero there and gives a multiple pole in p/d, or has p=0 there and makes d have multiplicity at least three. Both are impossible. At each q root with c nonzero, p(p-c)=0; p=c would also make p-c zero there and hence d have a double root away from c. Thus p=0.

If both q roots have c nonzero, then p=q. They are both type A, with residue factors h and y=k+h-g (the q coefficient vanishes). The two remaining roots of q-c are distinct and away from c, both type B with residue factors l=h-g and z=f-k-h (q=p=c there). The two old eigenvectors at the type A roots therefore span span(h,y); the other two span span(l,z). The two spans must be perpendicular, but h·l=m>0. Contradiction.

Consequently one q root rho is the zero of c (c is linear); the other alpha is not. We know p(alpha)=0. If p(rho)!=0, rho is simple and its residue is a multiple of g odot k. The two roots of p-c are away from rho and alpha, and are distinct type B roots. At each such root i write its vectors as A_i l±B_i Z_i with Z_i=q_i f-c_i(k+h), and the rho vectors as M g±N k. Subtracting old and new cross orthogonality, using l·k=-m and Z_i·g=-c_i n, gives

    A_i/(B_i c_i)=-(M/N) n/m = constant L_0.

The two old type B eigenvectors then span a plane containing f (both lie in span(f,L_0 l-k-h) and are independent). But f has nonzero pairing N j with the rho eigenvector M g+N k. Contradiction.

Thus p(rho)=0, and p=q=r by monicity and the two distinct roots rho,alpha. Let the remaining root of q-c be lambda, distinct from rho,alpha, so

    p=q=r=(Z-rho)(Z-alpha),
    c=(lambda-alpha)(Z-rho),
    d=(Z-rho)^2(Z-alpha)(Z-lambda).

This is the only possible nonscalar inverse pencil. The two remaining simple-root dyads have exactly the following residues:

    Res_alpha T = h odot y/(alpha-rho),
    Res_lambda T = l odot z/(lambda-rho),

where y=k+h-g and z=f-k-h. The coefficients follow from -c(alpha)/d'(alpha) and c(lambda)/d'(lambda) respectively. Their sum of leading dyads is D, since h odot y+l odot z=f odot h-f odot g+k odot g. Hence equivalently the whole resolvent difference is

    T = h odot y / ((Z-rho)(Z-alpha))
        + l odot z / ((Z-rho)(Z-lambda)).

The common invisible characteristic roots are rho of multiplicity two and alpha,lambda simple.

## 6. Extremal double root and integrality in the exceptional case

Write the unit old vectors of the two simple roots as A h+B y and C l+E z, with the primed ones obtained by negating the second coefficients. All four are nonzero and each pair of factors is perpendicular. The exact cross inner products are

    h·l=m,      h·z=-n,      y·l=a,      y·z=-b.

Adding and subtracting the old/new orthogonality identities gives

    (A/B)(C/E)=b/m,       (A/B)/(C/E)=a/n.

Put r_1=A/B, r_2=C/E. Thus r_1²=ab/(mn), r_2²=nb/(ma), and they have the same sign. The exact residue coefficients from section 5 give -2AB=1/(alpha-rho), -2CE=1/(lambda-rho). Using unit norms,

    alpha-rho= -(r_1² ||h||²+||y||²)/(2 r_1),
    lambda-rho= -(r_2² ||l||²+||z||²)/(2 r_2).

The two differences are nonzero with the same sign (the sign opposite r_1,r_2), so the double root is extremal. Their ratio is a positive rational number: the squared ratios and the squared norms are rational integers or rational numbers, and r_1/r_2=a/n is rational. No eigenvalue approximation is used.

The common K is rational (orthogonal complement of the integer walk matrix), so A restricted to it has a rational characteristic polynomial. Its monic characteristic polynomial divides the monic integral full characteristic polynomial; by Gauss's lemma it is integral. The unique double root rho is rational because any algebraic conjugate would have the same multiplicity, and as an algebraic integer it is an integer. If one of alpha,lambda were irrational, their degree-two factor would be irreducible over Q and the two would be conjugate. Applying this conjugation to the positive rational ratio (alpha-rho)/(lambda-rho) would give its reciprocal, so that ratio would equal one. This contradicts distinctness. Both simple roots are therefore integers.

There is also an explicit midpoint formula on K:

    F= rho I - (r_1 h h^T+r_1^{-1} y y^T+r_2 l l^T+r_2^{-1} z z^T)/2.

It follows by writing the spectral decompositions of the two parents, averaging their two simple projections and using -2AB=1/(alpha-rho), -2CE=1/(lambda-rho); the doubled eigenspace is the remaining complement. This formula may constrain actual binary midpoint entries and card motions further, but those conditions have not yet been used to close the exceptional branch.

## 6a. Binary midpoint bounds force all four leading multiplicity ratios

The explicit midpoint formula further gives nontrivial unsigned size restrictions, without a bound on total order. At any row i and any x in K,
because x is perpendicular to ones and F equals 1/2 at all changed entries,

    (F x)_i = sum_(j:D_ij=0) (F_ij-1/2) x_j.

Hence its absolute value is at most half the unsigned mass of x on the unchanged coordinates. We use rows oriented positively; a negative row simply negates the following evaluations.

At a pure g site the formula in section 6 gives (F f)_i=j/(2r_1). The unchanged part of the support of f consists solely of the f+k type of size j, proving |r_1|>=1. At an h+g site it gives (F f)_i=e/(2r_2); the unchanged f support is the pure f type of size e, so |r_2|>=1. These use h·f=l·f=0, y·f=j, z·f=e.

At a pure g site (F h)_i=r_2 m/2, since y·h=0 and l·h=m. The unchanged h support is exactly the h+g type of size n, hence m|r_2|<=n. At an h+g site (F l)_i=-r_1 m/2, by h·l=m and z·l=0. The unchanged l support is the pure g type of size a, hence m|r_1|<=a.

Finally at an h-k site the midpoint formula gives

    (F(h+k))_i=-r_1 n/2,

because (h+k)_i=0, h_i=l_i=1, y_i=z_i=0, h·(h+k)=n and l·(h+k)=0. The only unchanged row types at this site are pure k and h-k itself. The vector h+k has values of absolute one on the former and zero on the latter. Thus n|r_1|<=b. But the product relation from section 6 is |r_1 r_2|=b/m, so this last bound gives n<=m|r_2|. Combined with the opposing bound, we have equality; the ratio r_1/r_2=a/n then gives equality for the other shore as well.

In particular the exceptional nonscalar pencil necessarily satisfies, with sigma the common sign of r_1,r_2,

    r_1=sigma a/m,      r_2=sigma n/m,
    b=an/m,            a>=m, n>=m.

Equivalently the four leading sizes obey b m=a n. Moreover the midpoint bounds at pure g versus h+g and at h-k versus pure k are saturated. Each term it sums has maximal allowed signed magnitude, so the originally unchanged binary blocks between pure g and h+g have entries

    (1+sigma epsilon_i epsilon_j)/2,

and between h-k and pure k have entries

    (1-sigma epsilon_i epsilon_j)/2,

where epsilon_i is its actual row sign within the indicated type. These statements follow termwise from equality, not from assuming these zero-discrepancy blocks were already uniform.

Substituting the forced ratios into the two separation formulas gives

    alpha-rho= -sigma (a+b+n+m+m j/a)/2,
    lambda-rho= -sigma (a+b+n+m+m e/n)/2.

In particular a e!=n j in the nonscalar exceptional case, by alpha!=lambda (contrasting with the exact equality forced in the scalar branch). Since the eigenvalues are integers, these two explicit expressions must be integers. The remaining two positive sizes e,j and the unchanged exterior are still unrestricted except for the stated conditions, and this does not yet close the exceptional branch.

## 7. Audit, scope and attribution

The derivation uses positive unsigned multiplicities and the true Gram inner products of signed columns, not an assumed orthogonal coordinate basis. The polynomial inverse is a coordinate operator on K only, and all pole arguments follow from actual symmetric spectral decompositions. In particular the determinant counts multiplicity of roots, the c-nonzero cases explicitly handle a possible double root at its zero, and the scalar case does not infer a scalar D². The rank-one projection pairs in sections 2–6 are individually perpendicular even though the two pairs need not be mutually perpendicular. The fixed-plane contradictions use two independent old vectors of distinct roots, so they force inclusion of f in their actual span. The inner-product signs and Gram formulas were also checked by direct exact integer substitution on the six signed row types. No cardinality or exterior bound is imposed.

The scope is the 6f type at full-rank discrepancy in common walk corank four. Both scalar reflection and nonscalar three-root exceptional cases remain open. All other six-/five-type and general reconstruction status is unchanged. Credit [Stanić's rank-four signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488), [Shabbir switching note](https://amessbee.github.io/reconstruct/) and [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (full retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposes reconstruction for distinct full walk responses; it may overlap any distinct-response subcase here, but its full manuscript remains unavailable and no validity or priority determination is made. No specific prior 6f pencil dichotomy found in the bounded primary-source review. Self-audited only, no independent review or formal verification, no novelty guarantee. Retain on research.
