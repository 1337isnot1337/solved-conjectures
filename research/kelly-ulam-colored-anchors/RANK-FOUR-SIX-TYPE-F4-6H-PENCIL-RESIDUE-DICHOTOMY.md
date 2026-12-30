# Residue dichotomy for the proper six-type core 6h

30 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For the proper connected six-type signed discrepancy 6h (F4:024567 in the [ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md)) at common ordinary walk corank four and discrepancy rank four, a nonzero extra diagonal resolvent coefficient first reduces to a specific three-root pencil with two prescribed simple rank-two residue lines, then the binary midpoint equations exclude that exceptional pencil as well. If the coefficient is identically zero, the triangular F4 pencil gives either a scalar quadratic pencil or a two-plane reflection with equal mixed-type sizes. The remaining triangular branches are open. Arbitrary exterior; no general reconstruction claim. Self-audited only, no independent review or priority claim.

## 1. Signed types and the exact rank-two residue cone

Use the common ordinary-deck alignment and [F4 pencil representation](RANK-FOUR-F4-F5-PENCILS.md). Let A,A' be aligned deck mates, K their common four-dimensional invisible space, D=A'-A of rank four, T(Z)=(Z I-A')^{-1}-(Z I-A)^{-1}. Every entry of T has only simple real poles, T has zero full diagonal, and its leading term is Z^{-2}D. The restrictions on K are isospectral. With the signed column matrix in the order (f,h,k,g), the six nonempty projective row types here are

    g, h-k, h+g, h+k, f, f+k,

with positive unsigned sizes a,m,n,b,e,j, respectively. Each actual signed row is one of these or its negative; all other rows vanish. The discrepancy is D=f odot h-f odot g+k odot g as in F4, with x odot y=x y^T+y x^T.

The six zero-diagonal constraints on the coefficient matrix H of T force exactly the form

    H=[ 0 U t V ;
        U 2t 0 -t ;
        t 0 -2t W ;
        V -t W 0 ].

Indeed the pure f,g rows set those diagonals to zero. The h±k rows force H_hh+H_kk=0 and H_hk=0. The h+g and f+k rows set H_hg=-H_hh/2 and H_fk=H_hh/2 respectively. The leading coefficients of U,V,W are 1,-1,1 times Z^{-2}; t=O(Z^{-3}).

Every root of the invisible characteristic polynomial is a pole of T. If the corresponding old and new eigenprojectors agreed, their nonzero common eigenspace would be annihilated by D, contradicting invertibility of D on K. At a simple invisible root the residue is a nonzero difference of rank-one orthogonal projections, rank two (its trace is zero). Rank equals the rank of its coefficient matrix since the signed column map is injective.

For any rank-two coefficient matrix of the displayed form with t!=0, the central h,k principal block diag(2t,-2t) is invertible. Its Schur complement on the f,g block must vanish, giving

    U²=t²,     W²=t²,     V=-(U+W)/2.

This follows by writing the central-to-outer block [[U,-t],[t,W]] and multiplying by diag(1/(2t),-1/(2t)). Conversely these equations give rank two. For t=0 the determinant is U²W², so a rank-two residue must satisfy U W=0.

Use coefficient shorthand A_0=(1,0,-1) and B_0=(1,-1,1) in (U,V,W) coordinates; the latter is the leading discrepancy direction. The four distinct rank-two lines with nonzero t are therefore normalized by t=1 as

    L_A+ = ( A_0,1),    L_A- = (-A_0,1),
    L_B+ = ( B_0,1),    L_B- = (-B_0,1).

They span the three-dimensional space with coordinates A_0,B_0,t. Any three distinct normalized lines are linearly independent (the four points in the A_0,B_0 plane form the four vertices of a quadrilateral, no three collinear). Their unique linear relation up to scale is L_A++L_A-=L_B++L_B-. The line names here do not denote graph adjacency.

## 2. Nonzero t cannot occur with four simple invisible roots

Write the coefficient residue at each invisible root theta_i as H_i. The leading expansion gives

    sum H_i=0,       sum theta_i H_i=(B_0,0).

In particular sum t_i=sum theta_i t_i=0. If t is not identically zero, at least three distinct roots have nonzero t residues: one or two cannot satisfy both identities with distinct roots. If all four full invisible roots are simple, every nonzero-t residue is a nonzero multiple of one of the four normalized rank-two lines.

First suppose all four t residues are nonzero. If only one line occurs, the t moment identities force both matrix moments to have zero discrepancy, impossible. If two lines occur, the zero sum forces their group sums to vanish separately by independence. Each group therefore contains two roots. Since the theta-weighted t sum is zero, the leading discrepancy B_0 must be a nonzero multiple of the difference of the two normalized line directions. The only pair for which this is parallel to B_0 is L_B+,L_B-. (An A pair differs along A_0, and a mixed pair has a nonzero A_0 component.)

Those two B-lines have nonperpendicular rank-two ranges. More explicitly define

    x_+=f+h-k,   y_+=h+k-g,
    x_-=f-h-k,   y_-=h-k-g.

Each pair has disjoint coordinate supports and is perpendicular; x_+ odot y_+ is L_B+, and x_- odot y_- is -L_B-. This can be checked on the six actual row types or by direct coefficient multiplication. The cross pairing x_+·y_-=4m is nonzero. At two distinct simple roots with the same residue line, the two old unit eigenvectors lie in the fixed rank-two range of that line and, being orthogonal and independent, span it. Thus in the supposed two-line grouping, the two old eigenvectors for each group would span its respective rank-two range, and those ranges would be mutually perpendicular. The nonzero pairing contradicts this.

If exactly three distinct lines occur among the four roots, their independence forces each group's sum to vanish, requiring at least two nonzero residues per group and hence six roots. If all four lines occur, their unique relation forces t_A+=t_A- and t_B+=t_B-=-t_A+, nonzero. The A_0 component of the theta-weighted sum must vanish, giving t_A+(theta_A+-theta_A-)=0, contrary to distinct roots. This covers four nonzero t residues.

Next suppose exactly three t residues are nonzero, and denote the fourth, t-zero simple residue by H_0, at root theta_0. The zero sum implies H_0 belongs to span(A_0,B_0) with t=0. Since H_0 has rank two, its U W product vanishes. In coordinates s A_0+r B_0 this means (s+r)(-s+r)=0, i.e. s=+r or s=-r.

If all three nonzero residues use one line, their t sum forces H_0=0, impossible. If they use two distinct lines, the zero and theta-weighted t sums show that H_0 and the leading discrepancy are both multiples of the same difference of the two normalized lines. H_0 is nonzero, since one line occurs at exactly one root and has a nonzero t coefficient. That difference must again be parallel to B_0, which has U W!=0 and thus cannot be the rank-two t-zero residue. If three distinct lines occur, they consist of an opposite A pair plus one B line, or an opposite B pair plus one A line. In the first case, for their nonzero coefficients t_1,t_2,t_3 with sum zero, the A_0 component of their sum is t_1-t_2 and the B_0 component is ±t_3. The rank-two condition for H_0 gives t_1-t_2=±t_3, which with the zero sum forces t_1=0 or t_2=0. Likewise interchanging A and B covers the other case. Contradiction.

Hence every nonzero-t pencil must have exactly three distinct invisible roots, not four.

## 3. The precise exceptional three-root pencil

There are three distinct roots rho,alpha,lambda with rho doubled and alpha,lambda simple. All three t residues are nonzero by the two moment equations. The two simple residues lie on normalized lines L_i,L_j. Eliminating the rho residue by the zero-sum identity gives

    (B_0,0)=(alpha-rho)t_alpha L_i+(lambda-rho)t_lambda L_j.

Both coefficients are nonzero and their sum is zero from the t component. Thus the line difference must be parallel to B_0, which forces the two simple lines to be L_B+ and L_B-. In terms of the dyads P_+=x_+ odot y_+ and P_-=x_- odot y_- of section 2, D=(P_++P_-)/2. Assign alpha to P_+ and lambda to P_- by notation. Comparing the independent simple residue lines in the preceding equation gives the exact pencil

    T = P_+ / (2(Z-rho)(Z-alpha))
          + P_- / (2(Z-rho)(Z-lambda)).

The rho residue is their negative sum, by the zero-sum relation; no assertion of rank two at the doubled root is made. This is the sole nonzero-t branch.

The simple old unit vectors can be denoted A x_++B y_+ and C x_-+E y_-, with the primed ones obtained by negating the respective second coefficients. All four coefficients are nonzero by the elementary rank-one projector-difference fact (their differences have rank two in the individually perpendicular factor pairs). Direct inner products using the unsigned type sizes are

    x_+·x_-=e-n,      y_+·y_-=a-j,
    x_+·y_-=4m,       y_+·x_-=-4b.

Thus the ratios r_+=A/B and r_-=C/E satisfy

    r_+/r_-=b/m,       r_+ r_- (e-n)=-(a-j).

They have the same sign. In particular either e=n and a=j simultaneously, or the two differences e-n and a-j are nonzero of opposite signs. The exact residue sizes give

    -2 A B=1/(2(alpha-rho)),       -2 C E=1/(2(lambda-rho)).

As before this implies rho is extremal, since r_+,r_- have the same sign and

    alpha-rho=-(r_+² ||x_+||²+||y_+||²)/(4r_+),
    lambda-rho=-(r_-² ||x_-||²+||y_-||²)/(4r_-).

The doubled root rho is an integer by the monic integral characteristic polynomial of the rational invariant space K and its unique multiplicity two. If (e-n,a-j) are both nonzero, the squared ratios are rational by the product and ratio relations, and the ratio of the two separations is positive rational. The same algebraic-conjugate argument as in the 6f dichotomy then forces both simple roots to be integers. We do not assert integrality of the simple roots when both differences vanish.

The adjacency midpoint restriction in this branch is explicitly

    F= rho I - (r_+ x_+ x_+^T+r_+^-1 y_+ y_+^T
                   +r_- x_- x_-^T+r_-^-1 y_- y_-^T)/4.

This follows by averaging the two pairs of simple eigenprojections with the displayed residue sizes. It is available for further binary midpoint and card-motion restrictions.

## 3a. The binary midpoint forces the simple roots to coincide

In fact the exceptional pencil of section 3 is also impossible. At any h-k site, all entries from that site into the full f-support (the f and f+k types) are changed, hence their midpoint entries equal 1/2. Since f annihilates ones, (F f)_i=0 there. Similarly all entries into the g-support (g and h+g types) are changed and (F g)_i=0 there. These are exact binary adjacency conditions, not consequences of the orthogonal spectral decomposition alone.

Orient the site positively. Its x_+,y_+,x_-,y_- evaluations are 2,0,0,2. We have the exact inner products

    x_+·f=e,    y_-·f=-j,
    x_+·g=n,    y_-·g=-a.

The f and g evaluations at that site vanish. Substituting the midpoint formula from section 3 gives

    (F f)_i=-(r_+ e-j/r_-)/2=0,
    (F g)_i=-(r_+ n-a/r_-)/2=0.

Thus

    d=r_+ r_-=j/e=a/n>0.

Put R=b/m>0, so r_+/r_-=R by the earlier old/new simple-eigenvector orthogonality relation. Hence r_+²=d R, r_-²=d/R. Also a+j=d(n+e). With s=n+e the squared norms are

    ||x_+||²=4m+s,       ||y_+||²=4b+d s,
    ||x_-||²=4b+s,       ||y_-||²=4m+d s.

Let N_+=r_+² ||x_+||²+||y_+||² and N_-=r_-² ||x_-||²+||y_-||². Direct substitution gives

    N_+=4b(d+1)+d s(R+1),
    N_-=4m(d+1)+d s(R^(-1)+1).

Since b=R m, we have N_+=R N_-, while r_+=R r_-. The exact separation formulas of section 3 therefore imply

    alpha-rho=-N_+/(4r_+)=-N_-/(4r_-)=lambda-rho.

This contradicts the distinct simple roots. No separate integrality or positivity hypothesis on their signs is required. In particular the potential degenerate case e=n,a=j is covered as well.

All nonzero-t pencils are consequently excluded. Every possible 6h pair has t identically zero, and only the two triangular alternatives of the next section remain.

## 4. The t-zero branch

If t is identically zero, the matrix is precisely the triangular F4 pencil of the [F4 inverse theorem](RANK-FOUR-F4-F5-PENCILS.md):

    T=f odot h/p + k odot g/q + R(Z)(f odot g)/(p q),

where p,q are monic quadratics with distinct real roots individually and R is a quadratic with leading coefficient -1. If p=q, simple poles force R=-p and T=D/p, the common scalar pencil with two doubled roots. Its centered midpoint anticommutes with D and satisfies the scalar sum of squares, so the spectrum of D is symmetric by the argument of the 6f scalar dichotomy (pair nonextreme eigenvalues through the centered midpoint, balance extrema by trace zero).

The four signed triangles of the present discrepancy are (g,h-k,f) positive, (g,h+k,f) negative, (h-k,h+g,f+k) negative, and (h+g,h+k,f+k) positive. Thus

    tr D³=6(m-b)(a e-n j)=0.

Consequently in the scalar branch either m=b or a e=n j. This is only a necessary size restriction; no assertion that D² is scalar.

If p!=q, the exclusive simple-root residues have perpendicular factor pairs f,h+u g and g,k+v f. Adding the old/new eigenvector orthogonality equations forces h·k= b-m=0 by the previous F4 argument. Thus L=span(f,k) and R_0=span(h,g) are perpendicular; the two planes may have overlapping coordinate supports, but the entire pencil is cross-only in this splitting. Reflection negating one plane maps each simple old eigenvector to its primed line, and any shared double eigenspace is mapped by orthogonal complement. Hence the whole parent pair is conjugate by the corresponding regular orthogonal reflection, and m=b in this nonscalar t-zero branch. This does not itself yield an actual vertex permutation or reconstruction.

## 5. Scope and audit

The rank-two cone calculation uses the exact six diagonal constraints, and the rank two at simple poles follows from the full spectral projectors rather than a coordinate-rank approximation. In the four-simple-root analysis, all roots have nonzero residues by D invertibility, both leading moment identities are used, and the t-zero residue is not incorrectly treated as arbitrary rank four. The two-line impossibility uses actual old eigenvector planes spanned by two orthogonal old unit vectors at distinct roots. The exceptional three-root normalization fixes both coefficients through their two independent residue lines. The scalar argument only deduces symmetric D spectrum, not scalar D². The t-zero reflection is credited to the preexisting F4 pencil reduction.

The 6h type remains open with two branches: the triangular nonscalar reflection and the scalar common pencil. The nonzero-t exceptional case is excluded by the two binary midpoint vanishing equations, whose exact norm substitutions force coinciding simple roots. All other signed-core and general reconstruction status unchanged. Credit [Stanić's signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [Shabbir switching note](https://amessbee.github.io/reconstruct/) and [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposes distinct-response reconstruction; the full manuscript remains inaccessible and any overlap or subsumption is uncertain, no validation or priority conclusion. No specific prior 6h residue dichotomy found in bounded primary-source review. Self-audited only, no independent review/formal verification; retain on research.
