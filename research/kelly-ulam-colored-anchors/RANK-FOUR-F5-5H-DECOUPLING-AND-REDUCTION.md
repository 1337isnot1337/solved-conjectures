# 5h necessarily decouples; only one eight-plus-four active configuration remains

31 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In proper F5:23567 (5h), full walk corank four and rank-four aligned discrepancy force two perpendicular switching planes, in both scalar and nonscalar cases. All cases reconstruct except possibly a specific nonscalar configuration with F=C=G=4, H=8 and disjoint quadratics having explicit root gaps. Arbitrary exterior; the remaining configuration is not resolved. Direct written self-audit and exact finite support certificate, no independent mathematical review or priority claim.

## 1. Coordinates and complete cut count

The original types are h-k,h+k,h-g,h+g,f. Sign-switch the last two mixed evaluations to make their unique relation on four circuit evaluations all +1. Denote the corresponding signed indicator columns by a,b,c,d,e (the switched rows are a=h-k,b=h+k,c=-(h-g),d=-(h+g),e=f). This is coordinate notation, not a switching of the original simple graphs. In these coordinates K corresponds to coefficient vectors with q_a+q_b+q_c+q_d=0 and arbitrary q_e. The original signed vectors are

    f=e, h=a+b-c-d, k=-a+b, g=c-d.

Hence the discrepancy has entries

    ac=-1, ad=+1, bc=+1, bd=-1,
    ae=+1, be=+1, ce=-1, de=-1,

and all other unordered pairs zero. Write n_a=A_0,n_b=B_0,n_c=C_0,n_d=D_0,n_e=F for the positive type sizes. All inner products on coefficient vectors weight by these sizes.

Use the [circuit-plus-leaf simple-cut method](RANK-FOUR-F4-5B-SPECTRAL-CUT-REDUCTION.md) and [five-type cut argument](RANK-FOUR-F4-5G-SIMPLE-POLE-CLOSURE.md). A simple spectral projection difference is either unchanged or supported on the cross pairs of a nonempty disjoint old-sign partition. Each side has either zero or at least two of the four circuit types, since their coefficient sums vanish separately. There are 20 nonempty cuts plus empty. Pairwise orthogonality of old and primed eigenvectors at distinct simple roots forbids a one-coordinate common-support group of equal status or opposite status. Three roots (one doubled, two simple) impose edge cover≥1 and nonedges not exactly one; four simple roots impose edge cover≥2 and nonedge counts in {0,3,4}. The latter follows from the zero sum and D-weighted sum of all projection differences with distinct weights.

The [exact finite cut certificate](fiveh-simple-pole-cut-check.js) gives 10 coverage-compatible pairs and 7 after orthogonality, and 75 coverage-compatible quadruples and 15 after orthogonality. We also reproduced those counts and the actual support patterns with a separate direct ternary assignment implementation. The remaining cuts can be grouped as follows, where a bar separates flipped/unflipped parts, and sides may be exchanged:

- Pure cross-arm cut P = ab|cd.
- Leaf cut Q = I|e, with I a subset of the four circuit names.
- Mixed cut R = abe|cd or R' = ab|cde (equivalent by interchanging arms and using the original coordinate convention).

The three-root survivors are P with Q=abcd|e (one), and R with I=abc,abd,abcd, or their arm-exchanged partners (six). The four-simple-root survivors are P,P with two full leaf cuts (one); P and one mixed cut with two full leaf cuts (two); and two copies of one mixed cut with two leaf cuts, each containing the whole mixed leaf-side arm (12). These are exact structural counts, independent of signed sizes or graph orders.

## 2. The leaf moment identity

In both graphs the midpoint f-action is r_f f because every leaf-to-h entry changes and the signed leaf sum vanishes. No other active coordinate supports f, and the image lies in K. Thus

    A f=r_f f-(F/2)h,      A' f=r_f f+(F/2)h.

For any old simple eigenvector with e coefficient t at eigenvalue theta, this gives

    (theta-r_f)t=-(h dot phi)/2,

with the opposite sign for the primed eigenvector. If a simple root has mixed cut R=abe|cd, orient its old coefficients as (x,-x,y,-y,t) and flip abe in the primed vector. Here x,y,t are nonzero. The old/new leaf moment equations imply that the h inner products in the two parents agree (since t changes sign), hence (A_0-B_0)x=0. Consequently A_0=B_0. For cut R' the corresponding statement is C_0=D_0.

For a pure cut P the e coefficient is zero, so the h inner product is zero in both parents. Adding and subtracting these equalities gives A_0=B_0 and C_0=D_0, since both circuit-pair amplitudes are nonzero. In particular h,k,g are mutually perpendicular whenever a pure cut occurs.

## 3. No three-root mixed cut

Suppose the doubled root is rho, and the two simple roots alpha,beta carry R=abe|cd and Q=I|e with I containing a,b and at least one of c,d. (Interchange the original arm coordinates k and g to handle the other three patterns; the signs in the displayed convention then have the same form.) Let R_alpha,R_beta be the corresponding projection differences. Then D=(alpha-rho)R_alpha+(beta-rho)R_beta.

Set A_0=B_0=s by the leaf moment identity. Write old eigenvectors

    phi=(x,-x,y,-y,L x),
    psi=(u,u,(-1+L)u,(-1-L)u,w),

where x,y,u,w,L are nonzero. These forms follow directly from the circuit balance and the discrepancy entries: in the mixed cut the two circuit pairs are opposite; the ac entry belongs only to that cut, giving 2(alpha-rho)xy=1. The two edges ea and eb belong only to the leaf cut, giving equal u values and -2(beta-rho)uw=1. The e-c and e-d entries then give the displayed -1±L coefficients of psi. Zero at c or d is permitted, corresponding to L=±1. The primed phi flips abe and the primed psi flips e.

Set R=y/x, W=w/u, c_0=C_0+D_0, d_0=D_0-C_0. Adding old and primed orthogonality equations gives the equal-status group c,d,e equation

    R(d_0+c_0 L)+F L W=0.

Because the vectors are unit, their spectral gaps are

    alpha-rho=(2s+c_0 R²+F L²)/(2R),
    beta-rho=-(2s+C_0(1-L)²+D_0(1+L)²+F W²)/(2W).

The leaf moment identity gives

    alpha-r_f= -d_0 R/(2L),
    beta-r_f= -(2s+C_0(1-L)+D_0(1+L))/(2W).

Subtract the last two equations from the respective spectral-gap equations. The first difference simplifies by restricted orthogonality to

    r_f-rho = s/R + F L²/(2R)-F W/2,

while the second simplifies to

    r_f-rho = F L²/(2R)-F W/2.

(The expression C_0[(1-L)²-(1-L)]+D_0[(1+L)²-(1+L)] equals L d_0+L² c_0, which by orthogonality equals -F L² W/R.) Thus s/R=0, impossible because s>0 and R is finite nonzero. This excludes all six mixed three-root patterns, including the missing-one-coordinate leaf cuts.

## 4. No four-simple-root mixed cut

If the mixed cut R=abe|cd repeats twice, both old eigenvectors in that cut have coefficient forms (x,-x,y,-y,t), all nonzero. Choose either of the leaf-cut roots in the corresponding compatible quadruple. Its support contains a,b and at least one of c,d, and its e coefficient is nonzero. The equal-status common-support orthogonality group against this fixed leaf vector consists of e and its surviving c,d coordinates. Its equation fixes t/y to a single nonzero constant for both repeated R roots. (If that ratio were zero no such mixed root could exist.) By independence the two R eigenvectors therefore span exactly the plane generated by k and a fixed vector z in span(g,f) with nonzero f coefficient. This plane is invariant under A. Since A_0=B_0 by section 2, h dot k=0, and the leaf moment gives (A k) dot f=k dot A f=0. In the displayed invariant plane, the only line perpendicular to f is the k line. Thus k itself is an eigenvector. But the two distinct-root vectors spanning this plane both have nonzero c,d and e coordinates and hence neither is proportional to k, contradiction. The argument also holds for R'.

In a compatible quadruple with exactly one mixed cut, the other roots carry the pure cut P and two full leaf cuts abcd|e. Section 2 forces A_0=B_0 and C_0=D_0. Orthogonality, restricted separately to the two common-support groups of P against either full leaf root, forces the latter's a,b coordinates equal and c,d coordinates equal: the pure root has opposite nonzero coefficients on each arm and the matching weights on each pair coincide. By circuit balance these leaf-root circuit coordinates are proportional to h. Thus both leaf roots are in span(f,h), and they span that plane by independence. The mixed root has nonzero f coefficient, so cannot be perpendicular to both. Contradiction.

All mixed cuts have now been excluded. The only remaining four-simple-root pattern is pure,pure and full-leaf,full-leaf.

## 5. Exact decoupling

For the three-root surviving pure/full-leaf pair, the pure root implies h,k,g mutually perpendicular and the leaf is already disjoint. The weighted projection differences are precisely k odot g and f odot h, since their respective cross supports are disjoint and cover D. Thus their old and primed simple eigenlines lie in the corresponding two planes. The doubled root gives the remaining perpendicular line in each plane. For the four-simple-root case, the pure pair spans span(k,g) by its balanced circuit pair forms. The full leaf pair is perpendicular to that plane in both graphs, so spans span(f,h). Hence both planes in either case are invariant, and reflection of either coordinate line in each plane conjugates the two restrictions. Midpoint action is diagonal along f,h,k,g (from equal diagonal magnitudes and relative sign flip on the respective simple eigenvectors; the common root follows by complementary projection). In particular

    T=f odot h/p + k odot g/q

with two monic quadratic denominators. The scalar case was already independently established in [the scalar 5h closure](RANK-FOUR-F5-5H-SCALAR-CLOSURE.md). The equality p=q reconstructs there.

## 6. Only one nonscalar size configuration

With the established decoupling, the size/repetition arguments in sections 2, 4 and 5 of the scalar 5h proof apply unchanged except that the two invariant plane denominators are p,q rather than equal. Indeed every mixed omission sees each exclusive simple root (its old eigenvector has both nonzero coordinates in its own plane), and a shared double root is visible by its full-rank projection difference, so old-card invisible simplicity holds. Transposing a tiny leaf/arm cancels exactly its own switch while preserving matched omissions at fixed sites, and all common-scalar cycle/repeated-point arguments concern a single row or surviving dyad. Consequently only F=C=G=4, H=8 remains; the cases with both arms tiny are literal isomorphism, one tiny and one large arm are contradictory, and F=2 reconstructs. These deductions use no coincidence of p,q.

The all-large mixed four-cycle argument in section 3 of the scalar proof still implies r_k=r_g=r, and gives h restricted to J or Z as the degree contrast on that arm up to sign. It also maps f to +/- that arm's h restriction by induced isomorphism, so that h_J and h_Z are eigenvectors of their induced arm adjacencies with eigenvalue r_f (the leaf induced adjacency acts on f by r_f). Since these degree contrasts are balanced and perpendicular to k or g on their respective supports, the binary cross block (ones ones^T-k g^T)/2 between arms sends each contrast to zero on the other arm. The equation A h=r_h h-(H/2)f therefore gives r_h=r_f on both arms.

Hence the remaining exact quadratic denominators are

    p(z)=(z-r_f)^2-8,    q(z)=(z-r)^2-4.

The numbers r_f,r are integers by their action on signed ±1 eigenvectors of simple induced four-site graphs. Thus p has the irrational conjugate roots r_f ± 2 sqrt(2), while q has the integer roots r ± 2; they are disjoint. In particular no three-root candidate survives the ordinary-card size analysis. The sole remaining nonscalar branch has four simple invisible eigenvalues, F=C=G=4 (each mixed type of size two), no restriction on exterior. It requires a further global permutation or card-extension argument.

## 7. Audit

The algebra uses the two simple projectors only in the three-root case, and the spectral gap coefficients are nonzero. The displayed mixed coordinate forms follow from exact edge entries, not signs or numerical guesses. The division by L, R and W is valid since every relevant simple-cut coordinate is nonzero. The four-root invariant-plane contradiction uses e coefficient nonzero in the witness leaf vector and the actual A-invariance of the two repeated-root old eigenvectors' span. Scalarity was used only for the earlier scalar proof. The ordinary-card size reductions invoked here require matched omissions fixed by any literal transposition, which is explicit in that proof. The final root-gap identity handles the disjoint vs shared issue with exact irrationality, not a numerical check.

Attribution: [Stanić signed-core classification](https://amc-journal.eu/index.php/amc/article/download/3666/2272) and prior [ProofAtlas low-corank route](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof inaccessible). Renewed Dec 31 primary-source review still finds [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) advertised all-distinct full-walk result, full manuscript unavailable here; possible overlap, no validity or priority conclusion. Tiny-arm branch has repeated responses outside that advertised scope. Keep this unfinished remaining branch on research pending review.
