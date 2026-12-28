# The seven-type F4 core missing f+k is impossible

28 December 2026. Restricted ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643): at full ordinary walk corank four and rank-four aligned adjacency difference, the seven-type signed projective discrepancy core 7a (F4:0123456 in the proper-core ledger) cannot occur. All positive signed type multiplicities and arbitrary exterior are allowed. Both scalar and nonscalar pencils are excluded by symbolic arguments. General Kelly–Ulam and corank four remain open; written self-audit only, no independent review, formal verification or priority claim.

## 1. The change of coordinates forces the scalar pencil

Use original F4 column notation f,h,k,g from [F4/F5 pencils](RANK-FOUR-F4-F5-PENCILS.md). The retained types are

    g,k,h-k,h,h+g,h+k,f,

and

    D=A'-A=f odot h - f odot g + k odot g.

All four columns span K, the common four-dimensional walk-invisible space. Set l=h-g. This is an invertible change of coordinates, not signed switching of either adjacency. The two G types in this basis are l-g (up to overall row sign) and g, since the original pure g has l=-g and original h+g has l=0. The retained row types in f,l,k,g coordinates are therefore

    g,k,l-k,l,l-g,l+k,f.

Now D=f odot l+k odot g. In this representation f is supported only on its pure leaf, perpendicular to l,k,g; k is perpendicular to g. Also

    l^T g=-j<0,

where j is the original pure g size (strictly positive). We use this notation j only in this section.

The four axes plus l±k and l-g give exactly the F5 zero-diagonal quadratic coefficient kernel, with the two hk/hg cross coefficients (here lk/lg) zero. The polynomial inverse argument of the F5 pencil file consequently applies, giving

    T=f odot l/p + k odot g/q + R(f odot k)/(p q) + S(f odot g)/(p q),

with monic quadratics p,q having real distinct roots individually, deg R,deg S <=1, q dividing R S. At least one of R,S is zero: the proof in the pencil file uses only the orthogonality f perpendicular l,k,g and k perpendicular g, which we have. If p=q, absence of double poles gives T=D/p.

Suppose p!=q. Without loss of generality interchange k,g (and the labels of the two mixed polynomials) if necessary so that S=0. At an exclusive p root the unprimed/primed eigenvectors can be chosen of the form a f±b(l+rho k); at an exclusive q root they have form a' k±b'(g+tau f), with all coefficients a,b,a',b' nonzero. These are the rank-two differences of rank-one projectors on perpendicular factors in the pencil proof. Adding the orthogonality equations of the unprimed and primed pairs gives l perpendicular g. If no interchange was performed, this already contradicts l^T g=-j.

In either ordering, the pencil proof also gives a common orthogonal conjugator negating span(l,k) and fixing span(f,g) and K-perpendicular. It carries all the simple eigenspaces (and the orthogonal complement if there is a shared doubled root), so the midpoint F=(A+A')/2 commutes with it. Furthermore Ff is a scalar multiple of f: at every retained type with l nonzero, all midpoint entries to supp f equal 1/2, so Ff vanishes there by f balance. The l-only type, both l±k types, and l-g type together span the three coordinate evaluations l,k,g. These same evaluations span their three-dimensional coordinate space if k,g were interchanged. Thus Ff belongs to span(f), and by midpoint symmetry and the invariant shore span(f,g), Fg=r_g g as well. In this ordering

    A g=r_g g-(||g||²/2)k

by l perpendicular g.

For clarity, repeat the [F5 mixed numerator elimination](RANK-FOUR-F5-MISSING-H-RECONSTRUCTION.md), section 2, with l replacing h. At an exclusive p root alpha its eigenvector x=a f+b(l+rho k) is perpendicular to g. Pairing Ax=alpha x with g and using the preceding Ag identity yields l^T k+rho||k||²=0. Thus rho=c is the same at every exclusive p root. Since rho=R(alpha)/q(alpha), the degree bound gives R=c(q-p): with two exclusive roots, R-cq has both p roots and leading coefficient -c; with one shared root gamma, R vanishes there and so does q-p, while the exclusive root supplies a second zero of the linear polynomial R-c(q-p). At an exclusive q root beta the other eigenvector is y=a' k+b'(g-c f). Orthogonality now gives

    0=x^T y=-a b' c ||f||²,

since f is perpendicular to all three other columns, k perpendicular g, l perpendicular g, and l+c k perpendicular k. Hence c=0, R=0 and l perpendicular k. We have forced l perpendicular to both k and g, regardless of their interchange. This contradicts the original l^T g=-j<0. Therefore the nonscalar pencil cannot occur.

## 2. Scalar midpoint and exact type-size parity

Return to the original F4 columns f,h,k,g. We now know T=D/p. Write X=supp f (the pure f type only), Z=supp g (pure g and h+g), a=|X|,d=|Z|,j=|h+g|. Thus f is perpendicular to h,k,g, k perpendicular g, and g^T h=j with 0<j<d. All four columns have sum zero; a,d are positive even.

The midpoint F preserves L=span(f,g), because every entry to X or Z from either h±k type is 1/2 and the columns f,g have zero sums. Hence Ff,Fg vanish on both h±k evaluations, forcing their h,k coefficients zero. Put h0=h-(j/d)g. The discrepancy decomposes as

    D=f odot h0+k odot g+c0 f odot g,
    c0=j/d-1 !=0,

where h0,k are perpendicular to L. By the scalar-pencil lemma the exact centered midpoint obeys on K

    (F-tI)D+D(F-tI)=0,
    (F-tI)^2+D^2/4=delta^2 I.

Restrict the first identity to L. Because F preserves L and its perpendicular, the L-L exchange c0 f odot g anticommutes with the centered L midpoint. In normalized f,g coordinates a symmetric matrix anticommutes with a nonzero exchange exactly when its offdiagonal is zero and its trace zero. In particular Ff=r_f f and Fg=r_g g.

At a pure f vertex, Dg=(j-d)f+d k has value (j-d)f_v and Fg is zero there. The integer vector Ag=Fg-Dg/2 therefore forces d-j even. Since d is even, j is even; both G types have positive even sizes and d>=4.

The offdiagonal of the L-L block of the second scalar identity is zero. The centered F-square block is diagonal; the offdiagonal of D² on normalized f,g is sqrt(ad) (h0^T k), as the square of the L-L exchange is diagonal and the cross block has respective columns sqrt(a)h0,sqrt(d)k. Consequently h0^T k=h^T k=0. The two h±k types thus have the same positive size n. Balance of h gives the pure h size even because the other support sizes are j and 2n; balance of k gives pure k size even because its other support size is 2n. Both pure classes are nonempty, so at least two sites each.

These conclusions were derived from the valid centered scalar identities, not from an assertion that D² is scalar.

## 3. Actual card contradiction

The only possible repeated full walk responses are among the two pure f sites when a=2. Indeed any K vector with a nonzero h coefficient and zero k coefficient meets the pure h and both h±k types; with k nonzero and h zero it meets pure k and both mixed types; with both nonzero it meets both pure types and at least one mixed type. With neither it belongs to span(f,g), whose supports are disjoint and the g support has size at least four. Thus the two-coordinate K criterion proves this claim.

At any active deletion v the scalar-pencil card and double-conjugator saturation lemmas from [the seven-type missing-mixed proof](RANK-FOUR-F4-MISSING-MIXED-RECONSTRUCTION.md), section 3, bound the skew rank of every actual matched card permutation U by four. If equality holds, K_v is contained in its skew range and meets every other projective type in its support union. Rank four accommodates at most eight non-involutory sites; rank at most two accommodates at most four. Every changed paired site with distinct full response slopes within the changed support lies in a non-involutory actual cycle.

If a>=4, omit a site of either h±k type. Its D row changes exactly X union Z, at least eight sites and all slopes distinct. Rank four is forced. However saturation places the other pure h,k types as well as X and Z in the skew-support union, exceeding eight. Contradiction.

Hence a=2. Omit a pure f site v. Its row of D is a signed copy of h-g; the changed support consists of pure g (size d-j>=2), pure h (size >=2), and both h±k types (total 2n>=2). Thus at least six sites with distinct response slopes change, none in the repeated f support. Rank at most two cannot accommodate them. At rank four the skew-support union includes every other type, in particular Z (>=4), pure h (>=2), pure k (>=2), and both mixed types (>=2): at least ten sites. Again contradiction.

This excludes the scalar case, and section 1 excluded the nonscalar case. No signed-core 7a ambiguity at full walk corank four and rank-four discrepancy is possible.

## 4. Audit and attribution

The coordinate change l=h-g is invertible. The row l-g has an absorbed overall sign and is not silently confused with a switching of the original adjacency. The full F5 quadratic kernel remains valid because three retained mixed evaluations enforce the same two independent offdiagonal constraints. In the nonscalar proof the midpoint eigenvector argument uses actual half-entries only where l is nonzero; those retained evaluations span the three necessary coefficients even after interchanging k,g. The exclusive-root relation handles both disjoint and shared spectrum cases and uses the nonzero coordinates of rank-two projection differences. In the scalar argument the offdiagonal D² is derived on the actual invariant two-dimensional L, and no general scalar-D² claim enters. Parities follow from the individual balanced integer signed columns. Actual-card support saturation is applied only with distinct slopes on the changed set, including the possible repeated pure f pair outside the set in the last deletion. The proof has no computational parent-order restriction and no independent review.

The signed classification is credited to [Stanić, Figure 1 and Theorem 4.3](https://doi.org/10.26493/1855-3974.3666.43a). The [ProofAtlas record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credits earlier audit-sensitive spectral-frame methods; full retained argument remains inaccessible. Renewed source checking Dec 28 found no exact earlier 7a exclusion or accepted universal resolution. Recent Dufresne and Aravind–Monikandan reductions do not give this theorem; Wang's [indexed general proof claim](https://explore.openaire.eu/search/publication?pid=10.5281%2Fzenodo.19642359) remains inaccessible for full audit. Bounded search only, no priority assertion. Keep on research.
