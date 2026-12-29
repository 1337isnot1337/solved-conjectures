# Three six-type F4 cores are impossible: an isolated-leaf pencil obstruction

29 December 2026. Restricted theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At ordinary walk corank four and rank-four aligned adjacency discrepancy, the connected signed projective templates 6a, 6c and 6d in the [proper-core ledger](RANK-FOUR-PROPER-SIGNED-CORE-LEDGER.md) cannot occur. The same argument decouples the pencils of templates 6i and 6j, but does not yet reconstruct those two. All blowup multiplicities and the unchanged exterior are arbitrary. No independent mathematical review, formal verification or priority claim.

## 1. An abstract four-coordinate lemma

Let A,A' be ordinary-deck mates aligned by card occurrences, K their common four-dimensional walk-invisible space, and D=A'-A of rank four. Thus K=range D and the restrictions of A,A' to K are isospectral. Put F=(A+A')/2 and T=(zI-A')^(-1)-(zI-A)^(-1). The full diagonal of T is zero. Suppose there are independent real columns f,l,k,g spanning K such that

    D=f odot l+k odot g,
    f perpendicular to l,k,g,  k perpendicular to g,

where odot denotes the symmetric dyad. Suppose the diagonal-zero symmetric coefficient space in these coordinates is exactly

    H=[0 u v w; u 0 0 0; v 0 0 x; w 0 x 0]

and Ff=r_f f. Then necessarily l is perpendicular to both k and g; and T has only the two principal exchange coefficients.

Indeed if Z has columns f,l,k,g and T=Z H Z^T, the inverse identity on K gives H^(-1)=Z^T(zI-A)D|_K^(-1)(zI-A')Z, polynomial of degree at most two. From the inverse entries 12=1/u, 34=1/x, 23=-w/(ux), 24=-v/(ux), 22=2vw/(u^2 x), with symmetry, we obtain

    T=f odot l/p+k odot g/q+R(f odot k)/(pq)+S(f odot g)/(pq),

where p,q are monic quadratics, R,S have degree at most one, q divides RS. The leading coefficients follow from T=D/z²+O(z^-3). Since spectral resolvents of symmetric matrices have simple real poles, each p,q has two distinct real roots and R,S vanish at every shared root. All these statements follow also from the [F5 pencil calculation](RANK-FOUR-F4-F5-PENCILS.md) in this exact coordinate form.

If p=q, then R=S=0 and T=D/p. Each of the two roots of p has residue of rank four, so each is an eigenvalue of both restrictions with multiplicity at least two (rank of a difference of two rank-m projections is at most 2m). The four-dimensional space forces exactly these two eigenvalues with multiplicity two. Center A,A' at their common eigenvalue midpoint m and write C=F|_K-mI. The two restrictions C-D/2 and C+D/2 each square to the same scalar. Thus

    C D+D C=0,
    C²+D²/4=c I

for a real scalar c. This does not say D² is scalar on K. But since Cf=(r_f-m)f, it does imply D²f is a multiple of f. In our coordinates

    D² f=||f||² (||l||² f+(l^Tg)k+(l^Tk)g).

Independence forces l^Tg=l^Tk=0, as claimed.

Now let p!=q. First, R and S cannot both be nonzero. If both are nonzero, degree and divisibility force them to vanish at different roots of q and p,q to have disjoint roots. Each root of p or q has a rank-two residue, so all four invisible eigenvalues are simple. At the q root where R vanishes the residue is a nonzero multiple of g odot (k+rho f) with rho nonzero, and at the other q root it is a nonzero multiple of k odot (g+tau f) with tau nonzero. Each pair consists of perpendicular columns. For a rank-two difference of rank-one projections equal to a nonzero scalar multiple of x odot y for perpendicular x,y, the projection generators have the form a x+b y and a x-b y in the two graphs, with both coefficients nonzero. This follows by comparing diagonal and off-diagonal entries in their two-dimensional span. Add the two orthogonality equations between unprimed generators at the two distinct q roots and between primed generators: the result is a nonzero multiple of rho tau ||f||²=0, impossible. So at least one mixed polynomial vanishes.

By interchanging k,g if required, arrange S=0. Each exclusive root has rank-two residue and any shared root rank four: the latter coefficient matrix has the two nonzero principal exchanges, hence is invertible. Counting dimensions gives multiplicity one for exclusive roots and multiplicity two for a shared root. For a p-only root alpha and q-only root beta the respective unprimed generators have the forms

    x=a f+b(l+rho k),   rho=R(alpha)/q(alpha),
    y=a' k+b'(g+tau f), tau=R(beta)/p(beta),

with nonzero coefficients, and the primed generators reverse the signs of b and b'. Adding the two orthogonality identities gives l^Tg=0, since f perpendicular to l,k,g and k perpendicular to g. Consequently the planes span(f,g) and span(l,k) are perpendicular. The reflection Q fixing the former and negating the latter transports all simple eigenlines to the corresponding primed ones (possibly reversing an entire generator). At a shared root the doubled eigenspace is their orthogonal complement in K, so Q transports it as well. Extend Q by identity on K-perpendicular. Then A'=QAQ, hence F commutes with Q and preserves span(f,g). Since Ff=r_f f and F is symmetric, Fg=r_g g for a scalar r_g. In particular

    A g=r_g g-(||g||²/2)k.

For each p-only generator x above, x perpendicular to g. Taking the inner product of Ax=alpha x with g yields l^Tk+rho ||k||²=0. Thus rho is a constant d. If p,q have disjoint roots, R-d(q-p) is of degree at most one and vanishes at both p roots. If they share one root, it vanishes there as well as at the exclusive p root. In either case R=d(q-p). The q-only generator y then has tau=-d. Its orthogonality to x, together with (l+d k) perpendicular to k and g, gives

    0=x^T y=-a b' d ||f||².

Therefore d=0, R=0, l perpendicular to k, and the lemma is proved. This proof uses the scalar identity only along the proven F-eigenvector f; it does not infer D² scalar from scalar T. It is an ordinary-deck spectral obstruction, not an inference that Q itself is a graph isomorphism.

## 2. Apply to the three six-type F4 templates

Use the exact F4 row conventions (f,h,k,g) and zero-based indices of the [pencil file](RANK-FOUR-F4-F5-PENCILS.md). The three retained lists are

    6a: g,k,h-k,h,h+g,f;
    6c: g,k,h-k,h+g,h+k,f;
    6d: g,h-k,h,h+g,h+k,f.

Here the notation labels row evaluations rather than columns. Their D is f odot h - f odot g + k odot g. Set l=h-g as a column, so D=f odot l+k odot g. The f column lives only on the f type and is perpendicular to the other three columns. The k and g supports are disjoint. For all three row lists the zero-diagonal quadratic kernel in the original coordinates has zero diagonal entries and H_hk=H_hg=0, with no other constraints: in 6a all axes occur and the two mixed evaluations force these entries; in 6c the h axis is absent but the h±k pair and pure k axis force the h diagonal and hk entry zero; in 6d the k axis is absent but the h±k pair and pure h axis force the k diagonal and hk entry zero. In each case the h+g evaluation forces hg zero. The change of column h=l+g preserves exactly the kernel pattern H from section 1.

It remains to check the midpoint eigenvector condition. On each type where l is nonzero, adjacency entries to every member of the f type differ between A and A', hence all midpoint entries there are 1/2. Because f is perpendicular to the ones vector, Ff vanishes at those row evaluations. Moreover Ff belongs to K. The l-nonzero rows among the non-f types span the three-dimensional coordinate space of h,k,g: the pure g row, h-k row, and either pure h (6a,6d) or h+k (6c) give an explicit independent triple. Therefore Ff is a multiple of f. This argument uses all actual signs in the blowup, without requiring equal sizes or distinct walk responses.

But l^Tg=(h-g)^Tg equals minus the size of the pure g type: only the h+g type belongs to both h and g, whereas the pure g type belongs to g alone. The pure g type is nonempty in all three lists. Thus l^Tg<0, contradicting section 1. This excludes 6a,6c,6d in full, without any card-permutation cycle analysis.

## 3. Two further exact reductions

For F5 templates 6i (g,h-k,h-g,h+g,h+k,f) and 6j (h-k,h-g,h,h+g,h+k,f), use l=h. The quadratic kernel is again exactly the pattern of section 1: for 6i the pure g axis and h±g imply zero h diagonal and hg; h±k then force zero k diagonal and hk; for 6j the pure h axis and both opposite pairs directly give the two missing diagonals and the same mixed zeros. The f axis occurs in both. The signed f column is disjoint from all others, k and g have disjoint supports, and Ff vanishes on the four mixed types by the same midpoint argument. Those four evaluations span h,k,g, so Ff is a multiple of f. Section 1 yields pairwise orthogonal columns and no mixed pencil terms, including at p=q. In particular each pair of opposite mixed row types has equal multiplicity, by l^Tk=l^Tg=0. This is a genuine reduction for arbitrary exterior and multiplicities; it does not resolve either 6i or 6j. Further ordinary-card constraints are needed.

## 4. Audit and sources

The exact signed core classification comes from [Stanić, Characterization of signed graphs with rank at most four using star complements](https://doi.org/10.26493/1855-3974.3666.43a), accepted July 31 2026, Theorem 4.3 and Figure 1. The ledger establishes equivalence under switching and exchanging the parents; switching is absorbed in signed column evaluations, not applied to a simple adjacency. The earlier [ProofAtlas Graph Reconstruction Conjecture record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) describes low-corank spectral and finite-core routes; its retained full proof is inaccessible, so priority cannot be guaranteed. Renewed primary-source searches on Dec 29 found no exact earlier six-type obstruction or accepted general solution; [Farrugia 2612.33579](https://arxiv.org/abs/2612.33579) and [Zhu–Yue 2609.36895](https://arxiv.org/abs/2609.36895) concern walk-matrix equivalence at corank two, not this ordinary-deck rank-four branch.

Audit: cofactor identity uses the inverse only on K, and its quadratic coordinate form is valid for a nonorthonormal basis. Polynomial degree restrictions follow from the exact leading term, simple poles do not rely on simple full spectrum, and all residue multiplicities are obtained by the dimension-four count. The nonscalar orthogonality equations are applied only to distinct eigenvalues in both graphs; a shared root is handled by orthogonal complement, not a rank-one assumption. The scalar midpoint square identity is used along f alone. All three F4 spans and the strict sign of l^Tg follow directly from their nonempty row lists; no assumption on unsigned sizes beyond positivity or on graph order has entered. The two F5 variants are reduced, not excluded. General walk corank four and Kelly–Ulam remain open; keep this work on research pending independent review.
