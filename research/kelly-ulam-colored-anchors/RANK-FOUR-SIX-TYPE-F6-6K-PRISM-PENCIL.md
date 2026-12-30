# The 6k signed-prism pencil: scalar and three-root branches excluded

30 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The last proper connected six-type signed discrepancy, 6k (F6:123567 in the [ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md)), is a signed triangular prism: two positive triangles linked by a negative matching. At common ordinary walk corank four and rank-four discrepancy, the scalar quadratic pencil is impossible, and the remaining three-root pencil reconstructs or is contradicted by ordinary-card cycle bounds and partial-matching reciprocity. The four-simple-root branch reduces to a specific two-quadratic pencil with opposite sign choices at a pair of integer roots and an additional exact size relation. That branch remains open. Arbitrary unchanged exterior and graph order. Self-audited only; no independent review or priority claim.

## 1. The signed prism and its diagonal resolvent kernel

Use the common ordinary-deck alignment and the [signed-core ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md), and the known Stanić F6 tensor grid representation. Its off-diagonal six cells (indices 1,2,3,5,6,7, with zero-based lexicographic indexing of the 3 by 3 grid) have representative signed matrix

    0  0 -1  1  1  0
    0  0  1  0 -1  1
   -1  1  0  0  0  1
    1  0  0  0  1 -1
    1 -1  0  1  0  0
    0  1  1 -1  0  0.

The triples (0,3,4) and (2,5,1) each induce a positive triangle; their matching cross edges in the respective listed order are negative and all other cross entries are zero. Let A_i,B_i (i=0,1,2) be the actual signed type-indicator vectors for these two triples paired by the negative matching, with nonzero entries ±1 on their respective types, and positive unsigned sizes a_i,b_i. These vectors have disjoint supports. Set

    p_i=A_i+B_i,      z=sum_i (A_i-B_i),      p_sum=sum_i p_i.

The rank-four discrepancy D=A'-A is precisely

    D=(zz^T+p_sum p_sum^T)/2 - sum_i p_i p_i^T.

This follows by expanding the two positive triangles and the negative matching. The four vectors p_0,p_1,p_2,z are independent, and span K=im D, the common four-dimensional invisible space. Indeed the displayed coefficient matrix on these columns is the direct sum of (J_3/2-I_3) and the entry 1/2, invertible. In particular these columns annihilate ones. All exterior coordinates vanish.

The full aligned resolvent difference T(Z) has zero diagonal, leading term Z^{-2}D, support on K, and only real simple entry poles. Write T=Z_0 H Z_0^T in the signed column matrix Z_0 with the four preceding basis vectors. Each row of type A_i or B_i evaluates p_i at one and z at respectively plus or minus one, up to its overall sign. The zero-diagonal equations at both types give H_(i,z)=0 and H_ii=-H_zz. Thus

    H=diag(P,u),       P_ii=-u (i=0,1,2),

with P symmetric and arbitrary off-diagonal entries. Its inverse is a matrix polynomial of degree at most two by the standard resolvent inverse identity on K, since D is invertible there. The leading u is 1/(2Z²). Hence u=1/(2p(Z)), where p is a monic quadratic with two distinct real roots (no double entry pole).

Let chi be the common invisible characteristic polynomial. The full operator identity T=E'D E on K gives det H=constant/chi² with nonzero constant (the Gram determinant from the coordinate basis is fixed). Since det H=u det P, we have det P=constant*p/chi². Each invisible root is an actual pole of T: equality of its old/new nonzero projections would put their common range in ker D, impossible on K. At a root outside p of multiplicity r, det P has pole order 2r<=3, so r=1. At a p root the order is 2r-1<=3, so r<=2. Thus the only possibilities are four simple roots, one p root doubled plus two simple roots (one in p and one outside), or two doubled p roots.

The last is a scalar pencil T=D/p by the zero residue sum and leading moment. It is impossible: the scalar centered midpoint anticommutation/square identity makes D's spectrum symmetric, as proved in [the 6f scalar dichotomy](RANK-FOUR-SIX-TYPE-F4-6F-PENCIL-DICHOTOMY.md). The only triangles in the signed-prism discrepancy graph are the two positive triangles. Therefore

    tr D³=6(a_0 a_1 a_2+b_0 b_1 b_2)>0,

contrary to symmetry. The signs at individual type vertices cancel around a triangle, so this trace formula is valid for arbitrary signed blowups.

## 2. Rank-two residue structure

At a simple invisible root the residue is a nonzero difference of rank-one orthogonal projections of trace zero, hence rank two. Coordinate rank equals physical rank because the signed column map is injective.

At a simple root of p, u has nonzero residue c. The p-block of the residue has rank one (the z block contributes rank one and the total is rank two) and all three diagonal entries equal -c. A symmetric real rank-one matrix with those diagonals must be -c ss^T for a sign triple s. Hence the residue physically has form

    c (z z^T-l l^T),
    l=sum_i s_i p_i,     s_i in {+1,-1}.

The two factors (z+l)/2 and (z-l)/2 are signed vectors with disjoint supports, one of the matched types in each pair on each factor, and are perpendicular. At a simple root outside p, the z coefficient is zero; the residue has rank two on span(p_i), with three equal zero diagonal coefficients. Its three off-diagonal entries have product zero by its determinant. If nonzero it is a dyad with a pure p_i as one factor and a nonzero combination of the other two p directions as the other factor (a single edge permits either endpoint). Each old/new unit simple eigenvector lies in the residue range and, for a perpendicular dyad pair X,Y, can be written A X+B Y and A X-B Y respectively, up to signs, with nonzero coefficients. This is the elementary rank-one projection fact used in the preceding F4 and F6 pencil proofs.

## 3. The three-root pencil and its size equations

Suppose rho is the doubled p root, alpha the simple p root, and gamma the simple root outside p. At alpha the residue is (z z^T-l l^T)/(2(alpha-rho)). The identity sum of residues=0 and leading moment D give

    (gamma-rho) Res_gamma T
       =D-(z z^T-l l^T)/2
       =(p_sum p_sum^T+l l^T)/2-sum p_i p_i^T.

In the p basis this has zero diagonal and off-diagonal (1+s_i s_j)/2. If all three signs agree it has rank three, not rank two. Otherwise orient l so its one negative sign is at pair 0 and its positive signs at pairs 1,2. Thus l=-p_0+p_1+p_2, and the right side is exactly p_1 odot p_2. Put

    X=A_1+A_2-B_0,      Y=A_0-B_1-B_2,
    P=p_1,              Q=p_2.

Then z=X+Y,l=X-Y, D=X odot Y+P odot Q, and

    T=X odot Y/((Z-rho)(Z-alpha))
          +P odot Q/((Z-rho)(Z-gamma)).

These columns form a basis of K and each signed vector annihilates ones. The two paired factors X,Y and P,Q are individually perpendicular.

Write old simple vectors U X+V Y and S P+L Q, primed ones flipping the respective second factor. Put r=V/U, s=L/S, nonzero. Their cross inner products are X·P=a_1, X·Q=a_2, Y·P=-b_1, Y·Q=-b_2. Adding and subtracting the old/new orthogonality gives

    r s=a_1/b_2,       r/s=a_2/b_1.

In particular r,s have the same sign. The exact simple residue sizes yield

    -2 U V=1/(alpha-rho),       -2 S L=1/(gamma-rho).

The common midpoint on K is consequently

    F=rho I-(r^(-1) XX^T+r YY^T+s^(-1) PP^T+s QQ^T)/2.

Complement both whole graphs and then exchange the parents if necessary to normalize r,s>0; this preserves D and the equal-deck hypothesis, reverses the signs of the simple gaps and swaps the old/new relative coefficient signs, so it does achieve this choice. In this normalization rho is the maximum invisible root. We derive unsigned size bounds with the exact midpoint.

At a row, since every column under consideration annihilates ones and every changed midpoint entry is 1/2,

    (F c)_i = sum_(j:D_ij=0) (F_ij-1/2)c_j.

At a positive A_0 row, (FP)_i=r b_1/2. The sole unchanged part of P is B_1 of size b_1, so this value has magnitude at most b_1/2 and r<=1. At a positive B_0 row, (FP)_i=a_1/(2r), with sole unchanged P part A_1, so r>=1. Therefore r=1. At A_1, (FY)_i=b_1/(2s) with sole unchanged Y part B_2, so s>=b_1/b_2. At A_2, (FY)_i=s b_2/2 with sole unchanged Y part B_1, so s<=b_1/b_2. Hence

    a_1=b_1=x,   a_2=b_2=y,   r=1,   s=x/y.

Write a=a_0,b=b_0 and interchange paired indices 1,2 if useful. At A_0 the centered midpoint weights on B_1,B_2 are x/2,y/2, from the preceding FP,FQ evaluations. The weight on its own A_0 type is consequently rho-a/2, using the FY evaluation rho-(a+x+y)/2. Its exact bound is [-a/2,a/2-1], not just a symmetric bound, because its own loop is zero: after dividing by the row sign, the self contribution to F_ii-1/2 is -1/2. Similarly B_0 has own-type weight rho-b/2. Hence 0<=rho<=min(a,b)-1. At A_1 the sole unchanged P part is A_1 itself, and the exact FP value from F above is rho-(x+2y)/2. Bounding by [-x/2,x/2-1] gives y<=rho<=x+y-1. The A_2 argument gives x<=rho<=x+y-1. Consequently

    max(x,y)<=rho<=x+y-1,      a,b>=max(x,y)+1.

These bounds are independent of the exterior. The root separation formulas also simplify to

    rho-alpha=x+y+(a+b)/2,      rho-gamma=x+y.

We will need no integrality beyond the signed sizes.

## 4. Mixed-card skew bounds in the three-root branch

A repeated full response is a two-coordinate difference in K. In the original prism basis, the row values of a general K vector on paired types A_i,B_i are c_i+t,c_i-t times their signs. If t!=0 at least one type in every matched pair is nonzero, so there are at least three nonzero types. If t=0 any nonempty p_i contribution occupies both entire matched types. Thus the only possible repeats are within a size-two p_i support, necessarily two singleton types of opposite signs. Recall a,b>=2, so p_0 cannot be such a support.

Take an A_1 deletion. Its two simple eigenvector evaluations are nonzero (X,P appear, Y,Q vanish there). A regular rank-two orthogonal conjugator fixing this coordinate exists: the differences between the simple old/new vectors lie in span(Y,Q), which vanishes at the omitted site. Their differences are independent. As in [the 6f exceptional rotation closure](RANK-FOUR-SIX-TYPE-F4-6F-EXCEPTIONAL-ROTATION-CLOSURE.md), the projected pairs onto this two-plane have the same Gram matrix (outside projections agree), and their independence of differences makes the old projections a basis; their isometry on the plane extends by identity outside, maps both simple vectors and their doubled orthogonal complements, and conjugates A to A'. This argument needs no symmetry of the conjugator. Its difference from identity has range exactly span(Y,Q). The doubled rho eigenspace is visible at this deletion: if zero, equality of aligned projector diagonals would put the projected coordinate in both old and new simple spans. Their intersection is zero because the four old/new simple vectors span the independent X,Y,P,Q. Therefore all invisible roots are visible. The actual card residual is symmetric by the apex dimension bound, and the permutation skew rank is at most four. At equality its skew image contains span(Y,Q), using the rank expansion with the correct transpose for a nonsymmetric regular conjugator.

The rational changed support at A_1 is exactly the union of the two line supports Y and Q (the terms in their overlap cannot cancel identically since the two quadratic factors are distinct). It has size a+x+2y. At least a+x+2y-1_(x=1)-2*1_(y=1) of these sites have individually unique full responses; every such changed site is in a non-involutory actual cycle. At B_1 the same argument uses the regular plane span(X,Q), full root visibility, size b+x+2y and the same discount. At A_2 and B_2 interchange x,y and P,Q. If at least five changed sites are individually unique, skew rank must be four (rank two permits at most four such sites), and saturation puts the whole regular plane in the non-involutory cycle union of at most eight coordinates. In particular its total changed support size is then at most eight, even including repeated labels.

If both x,y>=2, all relevant sites are unique and a,b>=max(x,y)+1>=3; the A_1 support alone is at least 3+2+4=9, impossible. Thus take x=1, y>=1 by swapping paired indices 1 and 2. If y>=2, unique changed sites at A_1 number at least a+2y>=3y+1>=7. Saturation forces a+1+2y<=8, hence y=2,a=3, and from B_1 also b=3. If y=1, the lower bound on unique changed sites is a (or b); for a>=5 saturation forces a+3<=8, so a<=5, and similarly b<=5. We do not need to enumerate these remaining possibilities.

## 5. A tiny transposition closes the three-root branch

In every case left, P=p_1 has exactly two sites of opposite signs and Q_P is a literal transposition. We can absorb it into the second parent A''=Q_P A' Q_P, preserving every original matched omission except possibly its two labels.

The earlier exact ratios give old alpha direction z=X+Y, primed alpha direction l=X-Y=-p_0+P+Q, old gamma direction P+sQ, primed P-sQ. Since P and Q are disjoint and a_1=b_1, Q_P fixes z, negates P, and fixes Q. Thus it aligns the old/new gamma eigenlines and changes the primed alpha direction to l'=-p_0-P+Q. The alpha gap is (||X||²+||Y||²)/2=||z||²/2, since r=1. Defining

    X'=(z+l')/2 = A_2-B_0-B_1,
    Y'=(z-l')/2 = A_0+A_1-B_2,

the full realigned difference and its resolvent difference are exactly

    A''-A=X' odot Y',
    (Z I-A'')^(-1)-(Z I-A)^(-1)
       = X' odot Y'/((Z-rho)(Z-alpha)).

Indeed only the alpha eigenprojection and its complementary rho projector differ after this relabeling, with alpha residue equal to the displayed dyad coefficient; gamma is common. These two new signed factors are balanced, disjoint, and each selects one type from each matched pair. Their plane span(z,l') is perpendicular to the common gamma direction P+sQ, since z is orthogonal to P,Q and l'·(P+sQ)=-2+s*2y=0. Reflecting either X' or Y' therefore gives an orthogonal conjugation A to A'', fixing the other factor and the gamma line. Their squared norms are respectively b+1+y and a+1+y.

Choose a label on the Q support (which was not transposed) on each of X',Y'. Their old alpha direction z and common gamma direction have nonzero evaluations at these labels. The double rho root is also visible: a zero squared projection there in the old card's parent would also be zero in the new parent by aligned diagonal resolvent equality. The projected coordinate would then be in the intersection of span(z,gamma-direction) and span(l',gamma-direction), which is just the common gamma line; this is impossible since its pairing with z is nonzero and that line is perpendicular to z. Hence both simple roots and the double root are visible at these two matched omissions. The rank-one regular card reflector has symmetric residual and actual skew rank at most two.

For either signed support of X',Y', the only vectors of K supported there are its scalar multiples. Indeed a vector in the prism basis has values c_i±t on each matched pair; vanishing on the one excluded type in each pair sets all c_i to prescribed signs of t. Thus at the chosen Q omissions the scalar signed cycle-sum restriction forces the entire opposite signed support into an actual cycle. At skew rank at most two a support of at least four has size exactly four. If y=2 and a=b=3, both supports have size six, giving immediate contradiction. If y=1 their sizes are b+2,a+2, so both must equal four and a=b=2.

In the last case the tiny transposition moved exactly one label of each support, so three of the four omitted labels on each support remain matched. Each support's four full walk responses are pairwise distinct within that support, because its only invisible line supported there has four nonzero entries. The two chosen Q omissions established exact four-cycles with opposite signs at opposite positions by rank saturation, and ordinary card degrees give the same two-adjacent-level band on each support. At every other preserved omission, regardless of card residual dimensions there, compress the actual paired-point matching through unchanged points. The four distinct response slopes within the changed support cannot form a compressed fixed point or two-cycle. Hence the compressed permutation is a four-cycle; equality of deleted-card walk responses along its matched points gives the same local degree transition as for the actual cycle. The adjacent degree band therefore forces a unique common inverse-normalized orientation, as in the [sparse-leaf reciprocity proof](RANK-FOUR-F5-SPARSE-LEAF-EXCLUSION.md). This does not assert a bounded actual motion at an omitted label where gamma is unseen.

The [three-label reciprocity extension](RANK-FOUR-SIX-TYPE-F4-6F-SCALAR-TINY-RECIPROCITY.md) applies even though here only three matched labels are available on *each* side. Its forward secant differences on two distinct matched labels of the first support integrate a common quadratic diagonal formula on all four target labels. The reverse uses two matched labels of the second support and gives the reverse quadratic on all four first-support labels. Compare the two formulas on the three distinct preserved response functions on each side (three zeros suffice for degree at most two) to identify their quadratic and linear coefficients and force both constants zero. Both nonzero linear coefficients are thereby recovered on all four labels of each support. Equality of the two symmetric mean resolvent entries for the preserved three-by-three label pairs gives exactly the earlier identity B_Y N_X(v)=B_X N_Y(i) with nonzero B_X,B_Y. Fix any preserved i; it forces the neighbor sums constant on three vertices of X, which include both opposite pairs of its four-cycle. Consequently the neighbor sums are constant on all four X sites. Together with the signed zero-response sum and opposite-negated signs at opposite cycle positions, this forces a response repeat within X, contradiction. No card of either moved tiny label is presumed to remain aligned. This closes the last three-root case.

## 6. Four-simple-root reduction

For clarity we also record the necessary remaining four-simple-root form. Let alpha,beta be the two roots of p (the u denominator), and gamma,delta the other two roots. At the p roots write the two sign triples as s,s' and their vectors l,l'. Put c=1/(2(alpha-beta)). Their residues are c(zz^T-ll^T) and -c(zz^T-l'l'^T). The two outside-root residues are rank two supported on the three orthogonal p_i directions. The zero residue sum and leading moment constrain their off-diagonal entries.

The two sign triples cannot agree up to overall sign. In that case the two old simple eigenvectors at alpha,beta span the same physical plane span(z,l), and the primed ones likewise. All outside-root vectors of both parents are perpendicular to l. But the difference of their weighted projector contributions equals

    D-(zz^T-ll^T)/2
      =(p_sum p_sum^T+ll^T)/2-sum_i p_i p_i^T,

which has off-diagonal p-coordinate entries (1+s_i s_j)/2. At least two of the three signs agree; on such a coordinate this operator applied to l has nonzero coefficient (sum of positive norms with one common sign), contradiction.

Choose overall signs so the two distinct sign triples differ at precisely one index i, and the others are j,k. If s_j=s_k, the outside residues' sum on the jk entry is zero and their weighted sum there is one, because the p-root weighted contribution is -(1/2)s_j s_k while D's jk coefficient is 1/2. Thus both outside residues have nonzero jk entries. The outside residue sum on each of ij and ik is nonzero due the sign flip at i. Each rank-two zero-diagonal three-by-three outside block must have at least one off-diagonal zero. Consequently the two outside residues have respectively the two different missing edges ij and ik, and each has the other edge nonzero. Their factor pairs are a pure p_j and a combination of p_i,p_k, versus a pure p_k and a combination of p_i,p_j, possibly in reverse. The pure factors are perpendicular and the combinations have nonzero inner product through their sole common p_i component. Adding the old and new orthogonality identities of the two simple eigenvectors therefore gives a nonzero multiple of that latter inner product, impossible.

Thus the two unchanged signs must be opposite. Relabel matched pairs and orient the sign triples as l=p_i+p_j-p_k and l'=-p_i+p_j-p_k. The jk coefficient at both p-root residues is now the u coefficient, and the other two residues have jk entry zero (their sum and weighted sum there vanish, with distinct roots). Hence the p-block of the whole coefficient matrix has form

    P=[-u v w; v -u u; w u -u].

Its determinant is u(v+w)². The ij and ik entries of its inverse are both 1/(v+w), so the polynomial inverse identity gives v+w=1/q with q monic quadratic having precisely the other two simple roots gamma,delta. The difference of the jj and kk inverse entries is q(v-w)/u, polynomial of degree at most two. Its leading behavior is O(Z) because v,w have the same leading Z^{-2} coefficient. Therefore, for a polynomial R of degree at most one,

    u=1/(2p),       v=1/(2q)+R/(2p q),
    w=1/(2q)-R/(2p q).

The normalized sign residue at alpha gives R(alpha)=-q(alpha), and that at beta gives R(beta)=q(beta), so R is nonzero. The polynomials p,q have rational coefficients since the coefficient matrix and its inverse are rational functions over the rationals (the integral signed column matrix has a rational left inverse). They are monic quadratics dividing the monic integral invisible characteristic polynomial, and therefore integral. Moreover p splits over the rationals: if alpha,beta were conjugate quadratic roots, their normalized coefficient residues divided by the corresponding u residue would be conjugate. That normalized residue is the rational matrix diag(-ss^T,1), so the sign outer products would have to agree, already excluded. Thus alpha,beta are distinct integers. No integrality of gamma,delta is yet asserted.

One further necessary unsigned ratio follows from the old/new simple eigenvector orthogonality. Let the sizes of A_i,B_i be a,b, of A_j,B_j be c,d, and of A_k,B_k be e,f. At the p roots choose perpendicular factors

    X_alpha=A_i+A_j-B_k,     Y_alpha=-B_i-B_j+A_k,
    X_beta=-B_i+A_j-B_k,     Y_beta=A_i-B_j+A_k.

Let the two outside residue factors be p_i and respectively W_gamma,W_delta in span(p_j,p_k). Both W factors are independent: their sum (with the actual residue coefficients absorbed into W) is a nonzero multiple of p_j-p_k, while their theta-weighted sum has a nonzero component along p_j+p_k by the leading discrepancy off-diagonal moment.

Write r_alpha as the old simple coefficient ratio of Y_alpha to X_alpha, and for an outside root write r_0 for the old coefficient ratio of its W factor to p_i, with the corresponding primed relative signs reversed. Adding and subtracting their old/new orthogonality identities gives

    a+r_alpha r_0 (Y_alpha·W)=0,
    -r_alpha b+r_0 (X_alpha·W)=0.

Thus for both independent W vectors the ratio of linear forms (X_alpha·W)/(Y_alpha·W) is the same negative number -r_alpha² b/a. For W=s p_j+t p_k the forms are c s-f t and -d s+e t, respectively. Proportionality on their two-dimensional span forces

    c e=d f,       r_alpha²=a c/(b d).

The beta ratio has opposite sign, with r_beta/r_alpha=-b/a by the same cross orthogonality. This is a necessary remaining pencil and unsigned size restriction; it is not yet an ordinary-deck contradiction in the four-simple-root branch.

## 7. Scope and audit

The prism coefficient form follows directly from the two signed triangles and matching; the zero-diagonal block constraints do not depend on the unsigned multiplicities. The determinant pole argument treats a possible double p root separately. The three-root size equations use exact midpoint 1/2 on every changed entry and the diagonal self-exclusion, and the card bounds use a regular two-plane conjugator that actually fixes the omitted coordinate (with the correct transpose in the nonsymmetric skew expansion). Possible repeats are included explicitly. The literal tiny transposition aligns one simple line without pretending to preserve the two moved card labels. The final compressed cycles are inferred from actual preserved ordinary cards, and both polynomial comparisons in partial-label reciprocity use only three distinct response functions. The four-simple-root residue form is derived independently of the closed three-root case; no assertion of a full remaining closure is made.

The only open 6k branch is the stated four-simple-root mixed pencil. This is the last proper connected six-type branch; smaller/disconnected cores and rank-two discrepancy at corank four are also open. General Kelly–Ulam remains unresolved. Credit [Stanić's signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [Shabbir switching note](https://amessbee.github.io/reconstruct/) and [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) proposes reconstruction with pairwise distinct full walk sequences; several cases covered here explicitly allow repeats, while distinct-response cases may overlap. Full manuscript unavailable, no validity or priority determination. No precise prior signed-prism pencil restriction located in bounded primary-source review. Self-audited only, no independent review or formal verification; retain on research.
