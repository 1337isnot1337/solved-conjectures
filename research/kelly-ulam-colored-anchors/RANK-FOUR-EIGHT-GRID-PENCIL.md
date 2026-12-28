# The eight-cell grid ambiguity has an extremal double invisible eigenvalue

28 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Treats the eight-projective-row-type rank-four signed core obtained by deleting one cell of the maximal nine-cell grid, not all eight-type cores of Stanić's classification. The two-invisible-eigenvalue case is excluded completely. Any remaining case of this core has exactly three invisible eigenvalues, with one extremal eigenvalue doubled and two simple eigenvalues on the same side, and a bounded active support. Arbitrary graph order and exterior permitted. Self-audited only, no independent review, formal verification or priority claim.

## 1. Eight-cell basis and quadratic forms

Assume equal ordinary vertex-deleted decks, matched as in [the ordinary deck extraction](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md). The common invisible space K has dimension four, and D=A'-A has rank four. Assume the projective reduced signed adjacency core of D is switching-isomorphic to the nine-cell signed grid of [RANK-FOUR-NINE-TYPE-CORE.md](RANK-FOUR-NINE-TYPE-CORE.md) with exactly one cell removed. By grid symmetries label the missing cell (3,3). This is a well-defined subset of the known [Stanić rank-four classification](https://amc-journal.eu/index.php/amc/article/download/3666/2272), Theorem 4.3 and Fig. 1. Other reduced cores are not assumed equivalent.

Use signed indicators of the eight nonempty remaining classes. Choose the two-dimensional factor basis so the first two projective lines in each factor are (1,0),(0,1), and the third is (1,1). This is obtained from the row-sum-zero three-line representation by absorbing the minus sign of the third line in the signed class indicator. In tensor order 11,12,21,22 let Z be the n-by-4 matrix of coordinate evaluations, with row at a site in cell ij equal to its actual sign times the tensor of its factor lines, and exterior rows zero. The four columns are f,h,k,g in that order, and the exact signed core matrix gives

```math
D=D_1+D_2,\qquad D_1=fg^T+gf^T,\qquad D_2=-hk^T-kh^T .
```

Indeed the 2-by-2 skew form on each factor gives the tensor product with coefficients +1 across 11,22 and -1 across 12,21. The four columns are independent (the four corner cell types give the four tensor axes), and K=range(D)=range(Z). Sites of f and g have disjoint supports, as do h and k; the only full tensor cell that could support both diagonally opposite factors would be the missing (3,3). Each of f,g,h,k has three nonempty cell classes in its support. All four pairings between one of f,g and one of h,k are strictly positive: each pair has precisely one common side cell, with product of the two signed row entries +1. This assertion concerns these chosen columns, not the signs of the original graph edges.

Every symmetric matrix supported as an operator on K can be written Z H Z^T with H symmetric 4-by-4. Its full diagonal vanishes exactly when the quadratic form H vanishes on all eight class evaluations. The four corner cells impose H_{ii}=0. The four side cells (1,3),(2,3),(3,1),(3,2) impose H_{12}=H_{34}=H_{13}=H_{24}=0 in the indicated tensor order. The only remaining independent entries are H_{14} and H_{23}. Thus this quadratic kernel has dimension two and consists exactly of the span of D_1,D_2 as operators on K. This is valid for all signed class multiplicities.

Any nonzero bilinear tensor evaluation on the full 3-by-3 grid has support on at least four cells, as in the nine-grid proof. Removing one cell leaves at least three nonzero cell types. All eight remaining cells are nonempty, so no two-site difference e_i-e_j can lie in K. Consequently all full walk response functions are distinct, including exterior vertices.

## 2. The resolvent lies in a two-quadratic pencil

Write E=(zI-A)^(-1), E'=(zI-A')^(-1); these agree on K^perp and have equal full diagonals. Therefore, over the rational function field,

```math
E'-E=\alpha(z)D_1+\beta(z)D_2,
\qquad \alpha(z),\beta(z)=z^{-2}+O(z^{-3}).
```

Both coefficients are nonzero by the Laurent leading term D. Restrict all inverse operations to K where D is invertible. Let H_1 be the coordinate matrix exchanging positions 1,4 with all other entries zero, and H_2 exchanging 2,3. Then E'-E=Z(alpha H_1-beta H_2)Z^T. Since Z is a linear isomorphism from R^4 onto K, the resolvent inverse identity, sandwiched in its coordinates, gives

```math
\alpha^{-1}H_1-\beta^{-1}H_2
= Z^T(zI-A)D^{-1}(zI-A') Z .
```

Here we used H_1² and H_2² equal to the respective complementary coordinate projectors, so the inverse of alpha H_1-beta H_2 is alpha^(-1)H_1-beta^(-1)H_2. The right side has polynomial entries of degree at most two. Comparing its 14 and 23 entries yields monic real quadratic polynomials p,q such that

```math
E'-E=D_1/p(z)+D_2/q(z).
```

Since these two fixed matrices are linearly independent, a pole of either coefficient cannot be hidden by a pole of the other. The spectral expansion of symmetric resolvents has only simple poles at real eigenvalues, and the resolvent difference is supported only on K. Thus each of p,q has two distinct real roots, all in the common invisible spectrum.

If p=q, the scalar-pencil proof in [ONE-DIMENSIONAL-QUADRATIC-PENCIL.md](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md) applies from its inverse identity onward (it needs only E'-E=D/p, not the kernel dimension once this is known), giving exactly two invisible eigenvalues each of multiplicity two. We will exclude this case below.

Suppose p,q are different. If they have disjoint pairs of roots, all four roots are simple eigenvalues of each invisible restriction, since dim K=4. At a root of p, the residue of E'-E is a nonzero scalar times D_1, rank two, and is a difference of rank-one spectral projectors. Its range is the span of the unprimed and primed eigenvectors at that eigenvalue. Thus for both distinct p roots the unprimed eigenvectors lie in range(D_1)=span(f,g), and being orthogonal they span it. Likewise the two q roots span range(D_2)=span(h,k) with their unprimed eigenvectors. These spans would be orthogonal by symmetry of A, but f^T h>0. Contradiction.

Therefore p,q have one common root mu_0 and distinct other roots mu_1,mu_2 respectively. At mu_0 the residue is

```math
D_1/(\mu_0-\mu_1)+D_2/(\mu_0-\mu_2).
```

Both coefficients nonzero imply rank four by the complementary coordinate exchanges and full rank Z. A difference of rank-m spectral projectors has rank at most 2m, so the mu_0 multiplicity is at least two, and exactly two because the two other distinct roots each occur. Those two have multiplicity one. All invisible eigenvalues are exhausted.

## 3. The two simple eigenvalues lie on the same side

Use unit vectors F=f/||f||, G=g/||g||, H=h/||h||, J=k/||k||. The first two are orthogonal and the last two are orthogonal. Their cross inner products

```math
A_0=\langle F,H\rangle,\quad B_0=\langle F,J\rangle,
\quad C_0=\langle G,H\rangle,\quad D_0=\langle G,J\rangle
```

are all positive as shown in section 1.

The residue at mu_1 is a difference of rank-one projections onto eigenvectors of A',A, and has range span(F,G) and zero diagonal in that orthonormal basis. Its nonzero off-diagonal enforces equal absolute coefficients for the two unit eigenvectors and opposite relative signs. Choose them as

```math
u_1=aF+bG,\qquad u'_1=aF-bG,
\qquad a>0,\ b\ne0,\ a^2+b^2=1.
```

The analogous eigenvectors for mu_2 are u_2=cH+dJ and u'_2=cH-dJ, with c>0,d nonzero,c²+d²=1. Both unprimed vectors are orthogonal, and both primed vectors are orthogonal, because mu_1 and mu_2 are distinct. Adding and subtracting their inner-product equations gives

```math
acA_0+bdD_0=0,\qquad adB_0+bcC_0=0.
```

Hence b,d have opposite signs, and exact ratios are

```math
b^2/a^2=A_0 B_0/(C_0 D_0),
\qquad d^2/c^2=A_0 C_0/(B_0 D_0).
```

The offdiagonal residues give

```math
-2ab=||f||||g||/(\mu_1-\mu_0),
\qquad -2cd=-||h||||k||/(\mu_2-\mu_0).
```

Since b,d have opposite signs and a,c positive, the signs of mu_1-mu_0 and mu_2-mu_0 must coincide. Thus the double eigenvalue mu_0 is either strictly below both simple eigenvalues or strictly above both. We do not assume their ordering relative to one another.

For future deletion arguments, at any active v put x=P_K e_v, nonzero. In this three-eigenvalue branch its projection into the double eigenspace of either graph is nonzero. Otherwise equal diagonal resolvents imply equal squared projection norms at each eigenvalue for A,A', so x would belong to span(u_1,u_2) and span(u'_1,u'_2) simultaneously. These two spans have zero intersection: their decompositions in the direct sum span(f,g)+span(h,k) require a vector to lie in both distinct lines u_1,u'_1 and both distinct lines u_2,u'_2, forcing zero. Contradiction.

## 4. Exclude the coincident-pencil (two-eigenvalue) case

Suppose p=q instead. The two invisible eigenvalues have multiplicity two, and at each active omitted vertex all invisible card eigenspaces are simple by the scalar-pencil lemma. The double-conjugator argument of [RANK-FOUR-NINE-TYPE-EXCLUSION.md](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, uses only that spectral setup and D invertible, not the existence of all nine cell types. Thus for any actual matched card permutation U, rank skew(U)<=4, and if its skew rank is four then its skew range contains K_v={h in K:h_v=0} on survivor coordinates.

Choose v in any of the four side cells (row 3 or column 3). Its changed local-pair support Y is the union of the four complementary 2-by-2 cells, none missing because (3,3) lies in v's row or column. Indeed E'-E=D/p. The space K intersect R^Y is one-dimensional: to be supported there, a bilinear evaluation must vanish at all present cells in the row and column of v; each has at least two distinct projective factor lines, so both row and column constraints hold as in the full grid. Pairwise distinct full responses and the paired local coordinates therefore compress all Y to one even cycle of length at least four, by the exact argument in the nine-grid core proof.

If rank skew(U)=4, the union of supports of K_v contains every site in the seven other nonempty cells because none of their evaluations is proportional to evaluation at v. At most two nonreal pairs in U and at least seven supported sites force the long-cycle multiset to be (3,4) or (4,4). The compressed cycle containing all four nonempty Y cells must then be exactly one actual four-cycle, with each Y cell singleton and no migrants there. Its opposite sites u,w would need eval_u+eval_w proportional to eval_v because K_v is contained in its skew range. This is impossible by the tensor factor argument of the nine-grid exclusion: both have row and column different from v, so either their sum has the wrong common factor or has tensor rank two. Hence rank skew(U) cannot be four.

Therefore at each of the four side-cell omissions the skew rank is two (zero cannot supply a four-site compressed cycle), and the sole actual non-involutory cycle on Y has length four. In particular every cell in Y is singleton. As v ranges over the four nonempty side cells their changed complementary subgrids cover all eight cells, so all cell classes are singleton. Now omit, for example, the corner cell (1,1). Its changed row of D has exactly three nonzero entries: the complementary subgrid would have four cells, but (3,3) is missing. Three entries each +/-1 cannot sum to zero. This contradicts D1=0 from matched local degrees.

This eliminates p=q for this eight-cell core, without imposing a bound on the exterior or having to solve the degree-grid condition in the nine-cell proof.

## 5. Remaining three-eigenvalue case: bounded active support

Assume now p,q distinct with common extremal root, as in sections 2–3. At any side-cell omitted v both simple eigenvector projections are nonzero, because its tensor row uses one of f,g and one of h,k with nonzero respective coefficients. The double-eigenspace projection is also nonzero by section 3. Therefore every invisible eigenspace of the card is simple: at a full invisible eigenvalue with nonzero v evaluation, the apex zero-extension test in the pencil lemma gives exact multiplicity one less than full; at every other eigenvalue multiplicity at most one by extension along the apex constraint. This uses the same individual eigenvalue argument, not the two-eigenvalue premise.

Construct an orthogonal conjugator Q fixing x=P_K e_v and identity on K^perp by taking each eigenspace of A to corresponding eigenspace of A' and each projection of x to its counterpart (equal norms). There is a residual line in the double eigenspace perpendicular to x's projection; reflection there can ensure determinant +1 on K. Then rank(Q-I)=2 (nonidentity proper rotation in the three-dimensional x-perp). Thus any actual card permutation U satisfies rank skew(U)<=4 by the simple invisible spectrum argument.

For clarity consider v in side cell (1,3). Its row of Z has entries sigma_v in f,h and zero in g,k. Consequently the local paired-point changes are proportional to

```math
\sigma_v\big(g/p-k/q\big).
```

This is nonzero at every site in the supports of g or k: on their intersection (2,3) it is a signed multiple of 1/p-1/q, nonzero since p!=q. It is zero everywhere else. Thus the changed paired support is the five nonempty cells (2,1),(2,2),(2,3),(3,1),(3,2). By symmetry of the tensor indexing the other side omissions have analogous five-cell supports. More explicitly, v in (2,3) changes the union of f,h; v in (3,1) the union of g,h; v in (3,2) the union of f,k. On a shared cell the two coefficients have opposite signs before summing, so distinct p,q always prevent cancellation.

All these full profile lines are distinct, so each compressed cycle of changed paired points has length at least three (one- and two-cycles impossible by the line-intersection argument). We do not assert all such cycles even, because changes now have two different rational factors. Rank skew(U)<=2 could supply only one actual non-involutory cycle of length at most four, impossible with at least five changed sites. Hence rank skew(U)=4 and all changed sites are in its non-involutory cycles, whose union size is at most eight. Consequently each of the four five-cell support sizes is at most eight. The rank-saturation argument for this single conjugator also implies its movement plane is contained in the skew range; at v=(1,3) it is exactly span(g,k), because Q must map u_1,u_2 to u'_1,u'_2 (their v evaluations have the same sign and are nonzero), and (Q-I)u_1=-2bG,(Q-I)u_2=-2dJ. Corresponding statements for the other side cells follow from the signs of those v evaluations.

Let N_c be the total number of sites in the four corner cells (1,1),(1,2),(2,1),(2,2), and N_s in the four side cells. Each corner appears in two of the four five-cell supports and each side in three. Thus 2N_c+3N_s<=32, and N_s>=4 gives

```math
N_c+N_s\le14.
```

Moreover f,g,h,k lie in K and hence are individually orthogonal to ones. Their supports have even size; equivalently n_ij+n_i3+n_3j is even for every corner (i,j). These four sums are each at least four because each involves three nonempty cells. This is a necessary finite-active-core reduction, not yet an elimination of the three-eigenvalue case.

## 6. Attribution and audit

The signed row-type classification is from [Stanić, 2026, Thm 4.3/Fig. 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272). The [ProofAtlas research record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credits the quadratic-frame and higher-rank ambiguity direction, which remains open in its public account. Its full retained argument is unavailable; no priority claim. Bounded direct primary-source and registry review on Dec 28 found no accepted general Kelly–Ulam resolution. This proof treats only a signed core which is a one-cell deletion of F6; other eight-type cores must be investigated separately.

Self-audit: the signs of third factor lines have been absorbed into Z; it is a congruence on D, not a change of graph adjacencies. f,g and h,k are disjoint within each pair only because the ninth cell is absent; all four between-pair inner products are positively contributed by unique side cells. The inverse equation is on K where D and Z are invertible as maps; both rational coefficients are isolated by linearly independent exchanges and cannot have hidden nonreal or repeated poles. The disjoint-root contradiction uses both distinct unprimed eigenvectors in each two-dimensional range; shared-root rank four forces exact multiplicity two. The simple-pair eigenvector signs follow from their exact rank-one projection differences in orthonormal bases. The double projection at active v is nonzero by equality of full diagonal spectral weights, not an unproved genericity. In the coincident-pencil branch the double-conjugator skew argument still applies at side omissions; seven required supported sites imply actual cycle multiset (3,4) or (4,4), so the four nonempty changed types consume the actual four-cycle and cannot migrate. Taking all four side omissions forces singleton sizes everywhere, which contradicts corner row parity. In the distinct-pencil branch the invariant pair changed set is allowed to include unchanged adjacency cells where p and q differ; no even-cycle assertion is made there. Its rank-four skew and five-cell size bound allow arbitrary involutive exterior collars. The remaining three-eigenvalue case, other signed cores and rank-two alternatives are not solved. No independent review/formal verification. Keep on research.
