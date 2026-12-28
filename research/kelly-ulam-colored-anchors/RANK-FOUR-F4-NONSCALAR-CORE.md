# The nonscalar maximal F4 ambiguity reduces to fourteen active sites and disjoint spectra

28 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Following [scalar-F4 reconstruction](RANK-FOUR-F4-SCALAR-RECONSTRUCTION.md), treat the remaining nonscalar branch of the maximal F4 signed discrepancy core at full walk corank four. We show that the discrepancy is a pair of orthogonal invariant two-plane switches, its active support has exactly fourteen sites with fixed type sizes, and its invisible spectrum has four distinct eigenvalues. All exterior vertices are arbitrary. This is not a claim that the remaining F4 branch has been reconstructed. Self-audited only; no independent review, formal verification or priority claim.

## 1. Midpoint eigendirections and minimum support sizes

Use the F4 signed row types g,k,h-k,h,h+g,h+k,f,f+k and columns f,h,k,g of the common invisible space K, as in the corrected [F4/F5 pencil proof](RANK-FOUR-F4-F5-PENCILS.md). In particular

    D=f odot h - f odot g + k odot g,
    T=E'-E=f odot h/p + k odot g/q + R(z) f odot g/(p q),
    p!=q.

Here odot denotes uv^T+vu^T, p,q monic quadratics with simple real roots, R quadratic of leading coefficient -1. The prior proof in the nonscalar case gives h perpendicular k and the orthogonal conjugacy by Q_1 negating span(f,k) and fixing span(h,g) and K^perp. Its two shores are perpendicular. Let F=(A+A')/2, so F commutes with Q_1.

Write X=supp f, Z=supp g, a=|X|, d=|Z|, e=f^T k=|f+k|, j=g^T h=|h+g|. The disjoint supports X,Z each consist of two nonempty types and have even size. The midpoint-invariance proof in [scalar-F4 reconstruction](RANK-FOUR-F4-SCALAR-RECONSTRUCTION.md), section 2, does not use the scalar hypothesis: on each h±k type the midpoint entries to all of X and Z are 1/2, so Ff,Fg vanish there. K invariance and the two independent h±k evaluations imply F preserves L=span(f,g). Since f,g are in different eigenshores of Q_1 and F commutes with it, Ff belongs to span(f) and Fg to span(g).

On pure g sites, D f=a h+(e-a)g has value (e-a)g_v. Since Ff is zero there, (Af)_v=(a-e)g_v/2 is integral. Hence a-e is even and positive. As a is even, e is also even and positive. Symmetrically d-j and j are both even and positive. Therefore

    a,d>=4, and both types in each of X,Z have positive even size.

The repeated-response support test in the scalar-F4 proof depended only on the F4 row evaluations. It shows any two-coordinate K vector requires one of X,Z of size two. Thus all full response functions are distinct in the nonscalar branch, including exterior vertices.

## 2. Mixed deletions force both signed supports to have four sites

Fix v in either h+k or h-k type. At any p-only root alpha, the residue of T is proportional to f odot (h+rho g), rho=R(alpha)/q(alpha). At a q-only root beta it is proportional to g odot (k+tau f), tau=R(beta)/p(beta). Within each displayed pair the factors are orthogonal, and the unprimed eigenline has a nonzero component in each factor by the rank-two difference-of-rank-one-projections argument in the pencil proof. Since v has f_v=g_v=0 and h_v,k_v nonzero, all these simple invisible eigenlines have nonzero evaluation at v. If there is a common root, its rank-four residue is a difference of rank-two spectral projections, invertible on K. The equal diagonal spectral weights imply both projections of x=P_K e_v have equal norm; if zero they would contradict invertibility. Thus all invisible card eigenspaces at this deletion are simple by the apex zero-extension test: at any full invisible eigenvalue with nonzero evaluation its invisible card dimension is one less than its full invisible dimension, at other eigenvalues at most one.

There is an orientation-preserving conjugator on K fixing x at this deletion. In the shared-root case this follows by matching each eigenprojection of x and using the residual line in the doubled eigenspace to adjust determinant, as in the scalar-pencil card lemma. In the disjoint-root case we need justify the determinant instead of assuming it. Use the already known Q_1. An unprimed p-root generator has the form a_1 f+b_1(h+rho g). The vector Q_1 of that generator has identical evaluation at v (only the second term contributes). An unprimed q-root generator has the form a_2 g+b_2(k+tau f); Q_1 of it has the evaluation negated (only the second term contributes). Let S commute with A by acting as +I on the two simple p eigenlines and -I on the two simple q eigenlines. Then Q=Q_1 S maps each unprimed eigenline to the corresponding primed one with its old v evaluation unchanged. In particular Q fixes x, and det Q on K is (+1)(+1)=+1. In either case a real orientation-preserving orthogonal map on four-dimensional K fixing nonzero x has rank(Q-I)<=2. Extend it by identity on K^perp; the full Q fixes e_v.

For an actual old-to-new card isomorphism permutation U, the residual commuting symmetry is symmetric because card invisible eigenspaces are simple. Hence rank skew(U)<=4. The changed pair-fingerprint support is exactly X union Z: the T-row at v is h_v f/p+k_v g/q, and the supports are disjoint. Distinct full responses imply that after compressing actual cycles through unchanged points there are no one- or two-cycles on the changed support. Thus every changed site is in an actual non-involutory cycle. Two nonreal eigenvalue pairs allow at most eight such sites, so a+d<=8. By section 1, **a=d=4**. The pure f, f+k, pure g and h+g types are therefore each size two, so e=j=2. For either mixed omission the actual non-involutory cycles are precisely two 4-cycles covering X union Z.

## 3. The discrepancy is a decoupled pair of two-plane switches

Define

    h_0=h-g/2,   k_0=k-f/2.

These are perpendicular to L=span(f,g), mutually perpendicular (the two different orthogonal shores of Q_1), and nonzero. The F4 identity becomes

    D=f odot h_0+k_0 odot g.

The two correction half terms cancel the original negative f odot g exactly because e/a=j/d=1/2. As F preserves L and its perpendicular complement in K and commutes with Q_1, it preserves each of the four mutually perpendicular coordinate lines f,g,h_0,k_0. For example on the two-dimensional K intersect L^perp the two Q_1 eigenshores are exactly the k_0 and h_0 lines. Write their respective F eigenvalues as r_f,r_g,r_h,r_k. Then each of the two real planes span(f,h_0), span(g,k_0) is A- and A'-invariant, with opposite offdiagonal entries and equal diagonal entries. Their quadratic characteristic polynomials are exactly p and q, because their resolvent differences are the respective single exchanges divided by those monic quadratics, and comparing the coefficients of f odot h and k odot g with the original pencil determines the denominators. In particular

    T=f odot h_0/p+k_0 odot g/q.

Equivalently R=-(p+q)/2 in the earlier F4 pencil. This is not an assertion that either component switch can independently be made while preserving the ordinary deck.

## 4. Pure f and pure g deletions fix the other class sizes

Let H,J be the pure h and pure k class sizes, n the common size of each h±k class (equal by h^T k=0). Since h has support on H+2n+2 sites and is orthogonal to ones, H is even, hence at least two. Similarly J is even, at least two.

Omit a vertex v in either pure f or f+k. Its f coordinate is a nonzero sign, h_0(v)=g(v)=0, and k_0(v) is respectively -f_v/2 or +f_v/2. At all p-only eigenvalues the projection of x=P_K e_v is nonzero by its nonzero f coordinate and the nonzero two-plane cross coupling; at all q-only eigenvalues by its nonzero k_0 coordinate. The shared-root projection, if present, is nonzero by the rank-four residue as before. Card invisible eigenspaces are therefore simple.

The conjugator negating h_0 and g and fixing f and k_0 (and K^perp) maps A to A', fixes e_v and has rank of motion two. The changed full T-row at v is a nonzero signed multiple of

    h_0/p ± g/(2 q).

Its support is exactly the pure h and both h±k types together with all of Z. On the first types h_0=h, while on pure g and h+g respectively h_0=-g/2 and h_0=g/2. The mixed rational coefficients cannot cancel there identically because p!=q. Thus the changed support size is H+2n+4>=8. As all full slopes are distinct, every changed site is in a non-involutory actual card cycle. The simple card spectrum and rank-two conjugator bound skew by four, hence the support size is at most eight. It follows H=2,n=1. Symmetrically, omitting either pure g or h+g gives J=2.

We have proved the exact class sizes for any nonscalar F4 ambiguity:

    pure f, f+k, pure g, h+g, pure h, pure k: size 2 each;
    h+k, h-k: size 1 each.

The active support size is fourteen, independently of graph order. At any f-support omission, the changed paired support consists of all four H-only sites (pure h and h±k) and all four Z sites, exactly two actual 4-cycles. The rank-four skew saturation includes the conjugator movement plane span(h_0,g) in the actual skew range. It follows the pair of evaluations (h_0,g) at opposite positions on either cycle are negatives. The two pure g sites have (h_0,g)=g_v(-1/2,1) and the two h+g sites have g_v(1/2,1), two distinct nonzero projective directions from each other and from the H-only direction. Hence the two sites in each of pure g and h+g have opposite signs, since they must be opposite positions of an actual 4-cycle. Symmetrically both pure f and f+k types consist of opposite-sign pairs. These sign conclusions hold even though the full responses within each pair are distinct.

## 5. The shared-root spectral case is impossible

At these sizes the squared norms of f,g are four, and those of h_0,k_0 are five: each has four sites of absolute value one and four of absolute value 1/2. All four columns are orthogonal to ones.

In the f,h_0 plane the two adjacency matrices have diagonal entries r_f,r_h in the normalized coordinate basis and offdiagonal entries ∓sqrt(20)/2. Consequently

    p(z)=(z-r_f)(z-r_h)-5.

Likewise q(z)=(z-r_g)(z-r_k)-5.

All four r values are integers with bounds

    -2<=r_f,r_g<=1,     -3<=r_h,r_k<=2.

For r_f, at an f site h_0=0 and A f=r_f f-2h_0, so the signed integer coordinate (Af)_v/f_v determines r_f as an integer. The column f has two plus and two minus entries; at a site with f_v nonzero the contribution with its own sign cannot include itself (zero adjacency diagonal). Thus -2<=r_f<=1, and similarly r_g. For r_h, the invariant plane gives A h_0=r_h h_0-(5/2)f. At a pure g site f_v=0 and 2 h_0(v)=±1, so multiplying by two makes the integer-coordinate equation imply r_h is integer. On a pure h site f_v=0,h_0(v)=±1. The total positive mass of the balanced h_0 column is three (total absolute mass six), likewise negative mass. A same-sign neighbor sum cannot include the site's own unit contribution. Hence -3<=r_h<=2; analogously r_k. No full-degree or exterior-size assumption is invoked since these columns vanish outside their finite supports.

Suppose the two distinct monic integer quadratics p,q share a root. Their nonzero difference has degree at most one, so that root is rational and therefore integer by monicity; each other root is integer as well. The discriminant of either quadratic is

    (r_f-r_h)^2+20   or   (r_g-r_k)^2+20.

The allowed diagonal ranges have absolute difference at most four. Of the five possible values 20,21,24,29,36 only 36 is an integer square. Thus each absolute difference is four. The only possible ordered pairs (r_f,r_h) in the stated ranges with difference of absolute value four are (-2,2) and (1,-3), and likewise for (r_g,r_k). Their respective quadratic polynomials are z²-9, with roots -3 and 3, and z²+2z-8, with roots -4 and 2. These two root sets are disjoint. Thus two different quadratics from this list cannot share a root, whereas equal quadratics contradict p!=q. This rules out a shared root completely.

It follows that the nonscalar F4 branch can only have four simple invisible full eigenvalues. The two exact invariant plane switches and the fourteen-site size/sign constraints are necessary conditions, not a completed graph-isomorphism argument. The two quadratics may still have disjoint irrational roots.

## 6. Attribution and audit

The signed F4 core is Stanić's [published accepted manuscript](https://doi.org/10.26493/1855-3974.3666.43a), Figure 1/Theorem 4.3. The [ProofAtlas working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) already credits all-walk spectral and permutation-spectral reductions; its full retained proof is unavailable. A renewed direct primary-source check on Dec 28 found no accepted general resolution or exact earlier F4 reduction; no priority guarantee. Keep the work on research, without independent review.

Audit: the midpoint L invariance is reused only from the non-spectral part of the scalar-F4 theorem; the erroneous scalar-D² inference was removed in the preceding erratum and is not used here. The nonscalar Q_1 commutes with the midpoint by actual orthogonal conjugacy. Integer pure-type coordinate tests force positive even sizes, not arbitrary norm parity. At the first mixed deletion a proper conjugator in the disjoint-root case is explicitly constructed by the sign correction on the two q eigenlines, whereas a shared root permits a determinant correction on its residual eigline. This matters for rank two. Card simplicity refers to invisible eigenspaces, not the full card spectrum. Changes in T at the later f/g omissions can occur at adjacency-unchanged sites; the rational denominators differ, so those changes are included in the exact support count. The saturation uses the actual permutation and orthogonal reflection's movement plane, which is supported on survivors. Disjoint spectral planes use the exact bilinear decomposition after a=d=4, not a generic commutation assertion. The integer diagonal bounds use coordinates of the actual adjacency acting on balanced signed columns and the zero diagonal. The shared-root arithmetic compares the only two possible quadratic polynomials, not rounded eigenvalues. Unrestricted Kelly–Ulam remains open, as do this final nonscalar F4 branch and other rank-four/rank-two cases.
