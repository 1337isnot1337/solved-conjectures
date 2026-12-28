# Reconstruction for the seven-type F4 subcore without h+k

28 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643): at full ordinary walk corank four and rank-four aligned adjacency difference, a pair whose signed projective discrepancy core is the seven-type F4 obtained by dropping h+k is isomorphic, with arbitrary sizes on all seven retained nonempty signed types and arbitrary exterior. This is not a claim that every proper F4 subcore is reconstructible, or that corank four or the general conjecture is solved. Self-audited, no independent review, formal verification or priority claim.

## 1. The exact subcore forces a scalar pencil

Use the row coordinates of [F4/F5 pencils](RANK-FOUR-F4-F5-PENCILS.md). The retained row types are

    g,k,h-k,h,h+g,f,f+k.

In the zero-based F4 indexing of that file these are indices 0,1,2,3,4,6,7. There are four linearly independent signed columns f,h,k,g spanning the common four-dimensional walk-invisible space K. Let A,A' be ordinary-deck aligned, D=A'-A, T=(zI-A')^(-1)-(zI-A)^(-1), and let odot be the symmetric dyad. Then

    D=f odot h-f odot g+k odot g.

All four axes are present, as are mixed rows h-k,h+g,f+k. Thus their zero-diagonal quadratic equations give exactly the same three-dimensional coefficient kernel as the full F4 pencil: diagonal zero and H13=H23=H24=0 in f,h,k,g order. The rational inverse derivation in the pencil file therefore applies unchanged, giving

    T=f odot h/p+k odot g/q+R(f odot g)/(p q),

with p,q monic real quadratics each having two distinct roots, R quadratic with leading -1. If p=q, absence of double poles gives T=D/p. If p!=q, choose a p-only root alpha and a q-only root beta. As in that file, their rank-two residues give unprimed and primed eigenvectors a f±b(h+rho g) and a' g±b'(k+tau f) with nonzero a,b,a',b'. Adding the two orthogonality equations forces h^T k=0. Here h^T k is minus the positive size of the retained h-k type, because the h+k type is absent and every other product is zero. Contradiction. We are necessarily in the scalar pencil case T=D/p.

## 2. Midpoint invariance and sign support

Denote F=(A+A')/2, L=span(f,g), X=supp f, Z=supp g. The supports X,Z are disjoint. Put

    a=||f||², d=||g||², e=f^T k, j=g^T h.

The columns have sum zero, so a,d are positive even integers; e is the size of f+k, j the size of h+g, and both pure f/g types are nonempty.

The midpoint still preserves L even with only one h±k type. At any pure h site and at any h-k site every entry of D from that site to X is ±1 times f's respective signs. The corresponding midpoint entries are all 1/2 and Ff vanishes there, since f sums to zero. As Ff belongs to K, vanishing on the pure h and h-k evaluations forces its h and k coefficients zero. Similarly at pure k and h-k sites one obtains Fg=0 on those evaluations, because all midpoint entries to Z are 1/2. Thus Fg also belongs to L. Symmetry of F gives invariance of the orthogonal complement.

In this seven-type row list, if the h coefficient of a vector of K is nonzero and k coefficient zero, its pure h and h-k evaluations are nonzero, and at least one of h+g and pure g is nonzero. The complementary argument applies to a nonzero k coefficient alone using pure k,h-k,f+k,f. If both h,k coefficients are nonzero, the two pure h,k axes and at least one of each of h+g/g, f+k/f are nonzero. If both coefficients are zero, the vector is in span(f,g), supported on their disjoint two-type supports. It follows that full walk response repetitions can only be the two sites of X if a=2 or the two sites of Z if d=2 (opposite signs in either case). This uses the equality criterion e_i-e_j in K, not injectivity of responses as an extra hypothesis.

Put h_0=h-(j/d)g, k_0=k-(e/a)f. Thus h_0,k_0 are perpendicular to L, and

    D=f odot h_0+k_0 odot g+c_0 f odot g,
    c_0=e/a+j/d-1.

The scalar-pencil lemma gives anticommutation (F-tI)D+D(F-tI)=0 on K and scalar sum of squares (F-tI)²+D²/4=delta² I for the center t and positive half-gap delta of the two invisible eigenvalues. These are the valid scalar identities; D² itself need not be scalar.

If c_0!=0, the L-L block of D is a nonzero exchange matrix in normalized f,g basis. Since F preserves L, its centered L-block anticommutes with that exchange, hence is diagonal and in particular Ff is a multiple of f and Fg a multiple of g. If a=2 then e=1 and D f=2h-g. Evaluating A f=Ff-Df/2 at a pure g site would yield g_v/2, impossible for integer A,f. Thus if a=2 then c_0=0 and j=d/2. Likewise d=2 forces c_0=0 and e=a/2. This is the same integrality argument as [full F4 scalar reconstruction](RANK-FOUR-F4-SCALAR-RECONSTRUCTION.md), now with the corrected midpoint preservation proof for the absent type.

## 3. Scalar card bounds eliminate both large supports and constrain the one-sparse branch

The scalar-pencil and double-conjugator lemmas [here](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md) and [here](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, give for each active omission v and actual matched card permutation U

    rank(U-U^T)<=4,
    K_v={w in K:w_v=0} contained in range(U-U^T) if rank is 4.

The union of supports of K_v includes every site outside v's own core type, among the other six types, because their coordinate evaluations are not proportional to v's. At rank four the skew range is supported on at most eight non-involutory sites. At rank at most two it is supported on at most four such sites. On any changed paired support with distinct full response slopes, every changed site must lie in a non-involutory actual cycle: compression through unchanged sites cannot produce one/two cycles because its old/new points lie at distinct positions of fixed lines with distinct slopes. Changed support here is exactly the nonzero row support of D at v by the scalar resolvent.

If a,d>=4, omit an h-k site v. Its D row is a signed copy of f-g. The changed support X union Z has at least eight sites, all slopes distinct. Thus skew rank four, but K_v includes in its support union both X,Z and the nonempty pure h,k types, at least ten sites. Contradiction.

Assume a=2,d>=4, using symmetry for the other order. The symmetry is the simultaneous exchange f↔g, h↔k, which preserves D and takes the h-k type to its negative (absorbed in its signs); it also exchanges the two missing/retained mixed h±k types only by that sign, not by changing the absent type. Write n_h,n_k,n_m for the sizes of pure h,pure k,h-k. From section 2, e=1,j=d/2, and each of the two pure f/f+k types has one site. Omit the pure f vertex v. Its changed support is the pure g d/2 sites, pure h n_h sites, h-k n_m sites, since its D row is h-g and cancels on h+g. All slopes there are distinct (the f repeat is absent). The support size is even since D annihilates ones. The support union of K_v contains exactly all other active types, totaling

    1+d+n_h+n_k+n_m.

If d>=6 this exceeds eight, while the changed size d/2+n_h+n_m is at least five and even, hence at least six; impossible at skew rank at most two. So d=4.

For d=4 the same total is at least eight, and equality would require n_h=n_k=n_m=1. But k then has exactly three nonzero entries, at pure k, h-k, f+k, contradicting balance. Hence the total exceeds eight, skew rank at most two, and 2+n_h+n_m<=4 forces n_h=n_m=1. Balance of k now forces n_k even. Omit a pure g site. Its D row is k-f, whose changed support consists of n_k pure k sites, one h-k site and one pure f site. Although the two f sites share a full response, only one is changed here, so changed slopes are distinct. If n_k>=4 the changed size is at least six, and the other type total is 6+n_k>8, again impossible. Consequently n_k=2.

We have reduced the entire one-sparse possibility to exact sizes

    a=2,d=4,e=1,j=2,n_h=n_m=1,n_k=2,
    ||h||²=||k||²=4, h^T k=-1.

These are forced active class sizes, not a bound on the full graph order.

## 4. The last one-sparse sizes violate the scalar quadratic

With these sizes c_0=0, so relative to L and its perpendicular in K the discrepancy D is entirely cross-block. By section 2,
    
    F f=r_f f+beta g, F g=alpha f+r_g g,
    alpha=2 beta

by symmetry. At a pure g site the D row to X has one nonzero entry (to pure f) and one zero entry (to f+k). Since the first corresponding F entry is 1/2 and the second is binary, evaluating F f at that site with the two opposite signs of f gives beta=+1/2 or -1/2. The restriction of D f to X vanishes and the restriction of D g to Z vanishes. Thus r_f is the signed pair neighbor eigenvalue 0 or -1, and r_g is an integer between -2 and 1, since g has four balanced signs and three possible neighbors within its support.

On L in orthonormal basis f/sqrt(2),g/2 the midpoint matrix has diagonals r_f,r_g and off-diagonal beta sqrt(2). We compute the L-L block of D² using

    D f=2 h_0, D g=4 k_0,
    ||h_0||²=3, ||k_0||²=7/2, h_0^T k_0=-1.

Thus that block is

    [6, -sqrt(8); -sqrt(8), 14].

The scalar sum-of-squares identity on L, using actual F invariance, gives from its off-diagonal and difference of diagonals the two exact equations

    beta(r_f+r_g-2t)=1/2,
    (r_f-r_g)(r_f+r_g-2t)=2.

Because beta=±1/2, the center sum r_f+r_g-2t equals +1 or -1 accordingly, and r_f-r_g equals +2 or -2 with the corresponding sign. The allowed r values force exactly

    beta=1/2: r_f=0, r_g=-2, t=-3/2;
    beta=-1/2: r_f=-1, r_g=1, t=1/2.

Next apply scalar anticommutation (F-tI)D+D(F-tI)=0 to f. Since D f=2h_0, D g=4k_0, it gives

    F h_0=(2t-r_f)h_0-2 beta k_0.

At the pure h singleton v we have f_v=g_v=k_v=0 and h_v=±1. Since h=h_0+(1/2)g and Fg belongs to L, this yields (Fh)_v=(2t-r_f)h_v. Also (Dh)_v=0 there, so

    (A h)_v=(2t-r_f)h_v.

In the first of the two exact cases the coefficient 2t-r_f is -3; in the second it is +2. But h has four balanced nonzero signs, and at any h site a zero-diagonal binary adjacency can choose at most one other same-sign h neighbor and at most two opposite-sign h neighbors. Its signed coefficient (Ah)_v/h_v must be between -2 and 1. Neither value is possible. This excludes the final one-sparse branch.

## 5. Both supports sparse give a literal graph isomorphism

Only a=d=2 remain. Then e=j=1, c_0=0 and F preserves L. The reflection that negates span(f,g) and fixes its orthogonal complement is literally the two disjoint transpositions of the opposite-sign two-site supports. It commutes with F and reverses D because D is entirely off-diagonal between L and its perpendicular. Thus it conjugates A=F-D/2 to A'=F+D/2. This proves the stated reconstruction theorem, including the possibility of repeated walk responses and arbitrary exterior.

## 6. Attribution and audit

The proof uses the signed-core representation of [Stanić's accepted classification](https://amc-journal.eu/index.php/amc/article/download/3666/2272), Theorem 4.3 and Figure 1 (DOI 10.26493/1855-3974.3666.43a). The full F4 pencil's nonscalar t=0 conclusion remains valid because the single surviving h-k evaluation still imposes the same quadratic constraint. Midpoint preservation is proved with the pure h and k axes, not by pretending both h±k types remain. The scalar inverse yields the sum of squares and anticommutation identities but does not imply scalar D². All repeated-response possibilities were accounted for; slope distinctness is required only among changed points, including the pure g omission in the one-sparse branch. Each support bound uses actual card permutations and the two-conjugator rank saturation rather than arbitrary pair-fingerprint matching. The last numerical values are exact forced symbolic coefficients from invariance and support counts at arbitrary parent order, not a graph-order search.

[ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) records prior spectral-frame and audit-sensitive low-corank routes; its retained full proof is unavailable. Refreshed December 28 direct primary-source and index queries found no exact earlier theorem for this subcore or accepted full reconstruction result. No priority claim. Other proper signed cores, disconnected rank-four discrepancies and rank-two at corank four remain open; all work on research pending consolidated independent review.
