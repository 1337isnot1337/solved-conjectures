# The three-type opposite shore of 5c has at most eight sites

31 December 2026. Uniform partial ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), common walk corank four, aligned rank-four discrepancy F4:01346 (5c). All pure leaf sizes are already at most four. Here the entire other shore has at most eight sites, even for nonscalar pencils, so its type-size triple is (2,2,2) or a permutation of (4,2,2). This is a structural multiplicity reduction with arbitrary exterior and total graph order, not a reconstruction theorem or a numerical graph-order result. Self-audited; no independent review or priority claim.

## 1. Two-shore setup and omitted-leaf skew bound

Use [the 5c scalar theorem](RANK-FOUR-F4-5C-SCALAR-CLOSURE.md) for its geometry and parity, and [the nonscalar leaf bound](RANK-FOUR-F4-5C-LEAF-SUPPORT-BOUND.md). The common invisible space is K=L plus R orthogonally, with

    L=span(f,k), R=span(r,g), r=h-g,
    D=A'-A=f odot r+k odot g.

The f,k pure signed leaves have disjoint supports of positive even size m,n (each 2 or 4). The R shore consists of pure h, pure g and mixed h+g row types, of strictly positive even sizes H,G,M respectively. In the (r,g) coordinates the three types have evaluations (1,0),(-1,1),(0,1) up to the actual signed row sign. In particular r dot g=-G is nonzero. Every R site has unique full walk response: if a difference of two standard basis vectors lies in K and is nonzero on R, its R component is nonzero on at least two of the three even-sized types, hence at least four sites. Such a vector cannot be a two-coordinate difference.

The midpoint F preserves L,R, and the cross block of A between them is invertible. Reflecting R gives a regular orthogonal conjugation A→A' fixing any omitted leaf coordinate, and the two-parent full resolvent difference T has only cross blocks between L,R. Each invisible eigenspace of A projects injectively on each shore, so its multiplicity is at most two; a doubled eigenspace is visible at every active omitted projection. Each leaf projection sees at least two distinct roots, since a nonzero vector confined to L cannot itself be an eigenvector. Write b(v) for the number of unseen simple invisible roots, so b(v)<=2. Call a leaf omission low if b(v)<=1, high if b(v)=2.

At a matched leaf omission v the actual permutation P factors as q B, where q reflects R (rank two away from identity) on survivors and B commutes with the old card and fixes its walk space. The apex bound gives rank(B-B^T)<=2b(v), hence rank(P-P^T)<=4+2b(v). Each changed R site, unique by the preceding paragraph, lies on a non-involutory permutation cycle.

## 2. A low leaf omission cannot change ten or more R sites

Suppose a low leaf omission changes at least ten R sites. The cycle-size bound (at most twice the skew rank in sites) forces skew rank six. Equality in the bound above then forces b(v)=1, rank(B-B^T)=2, and the entire reflected plane R plus the residual skew range to lie in the skew range N of P. The latter residual range contains an original unseen simple invisible eigenvector phi, restricted to the survivor coordinates: it is the two-dimensional enlarged invisible card eigenspace at that root. The original phi has a nonzero L component and a nonzero R component by cross-block invertibility; its L component vanishes at v and hence is supported on the other whole leaf, with at least two sites.

Thus N has coordinate support on at least ten R sites and at least two disjoint L sites. At rank six its cycle union has at most twelve sites, forcing exactly twelve, precisely three four-cycles. On N the actual P is a quarter-turn J (J²=-I and J^T=-J). Since R is contained in N, q preserves N and negates R in it. Decompose N=R plus W orthogonally, dim W=4. On N,

    B-B^T=qJ+Jq=diag(-2J_RR,2J_WW).

Since J is invertible, ker(J_WW) has dimension at most two (J maps it injectively into R); hence rank(J_WW)>=2. The entire skew rank of B is two, so J_RR=0 and its residual skew range lies in W, perpendicular to R. But it contains phi with nonzero R component, contradiction. This is the [ten-site compression lemma](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md), with the shores interchanged and the exact unseen support stated. It works also when the other leaf has only two sites or repeated responses.

In particular, if H+G+M>=10, no low leaf omission can have a resolvent-difference row changing all three R types.

## 3. A one-arm leaf row forces the other omission low and full

Suppose at an f omission the exact resolvent-difference row is zero on the mixed h+g third type. This is the only possibly zero type, since the leading discrepancy on h,g is nonzero. Let u=P_K e_j for a positive or sign-normalized coordinate j of the mixed h+g type, so u is in R, u dot r=0 and u dot g=1. Because f is the pure omitted direction and A' is obtained by reflecting R, the restricted resolvent-difference column at that omission is a nonzero fixed scalar times the R component of (zI-A|K)^(-1) f. Its vanishing at j therefore states

    <u,(zI-A|K)^(-1) f>=0 identically.

Thus u is perpendicular to the cyclic subspace of f. Since A|K is symmetric, the cyclic subspaces of f and u are perpendicular: Laurent coefficients give <u,A^j f>=0 for all j, and <A^i u,A^j f>=<u,A^(i+j) f>. Both cyclic subspaces have dimension at least two by cross-block invertibility. K has dimension four, so they are complementary invariant planes V=cyc(f), W=cyc(u), each with precisely two distinct visible roots.

Write F f=a f+c k for scalar c. The exact action gives

    A f=a f+c k-(m/2)r,

therefore V=span(f,c k-(m/2)r). We have c≠0: otherwise V=span(f,r), but <k,A r>=-(n/2)<g,r> is nonzero because g dot r=-G, violating invariance of that plane and k perpendicular to it. Each of V's two normalized eigenvectors has nonzero component along both f and the perpendicular second vector (the off-diagonal coupling in this basis is nonzero). Its k component is therefore nonzero, and its R component is a nonzero multiple of r. The vector k belongs to neither V nor V-perpendicular: it has nonzero inner product with the second V vector, and cannot be a linear combination of the two V vectors because its R component is zero while the second vector has a nonzero r component. Thus k sees both simple-in-V roots and at least one root of W. At most one simple invisible root is unseen: the k omission is low.

Since the scalar two-root branch has already been reconstructed, at least one of the two V roots is not a W root (otherwise both planes would have the same two roots and the full invisible spectrum would have only two). At such a root the invisible spectral projection difference at a k omission has a nonzero R component proportional to r: the primed projection is the conjugate by the R reflection, k is fixed by it, and the unique V eigenvector has both nonzero k inner product and nonzero r component. Contributions on the common walk space cancel even if that root occurs there. The pure h type is therefore changed at the k omission, and the leading adjacency row on g and mixed h+g types is already nonzero. All three R types change at this low k omission.

The symmetric statement for a k row zero at the pure h type follows by exchanging f,k and r,g: the opposite pure h projection is perpendicular to g, and the same inner product g dot r=-G is nonzero. The argument uses neither equal leaf sizes nor scalarity of the two plane pencils. No assumption that the two plane spectra are disjoint is necessary; only a unique root of V is used, guaranteed by the nonscalar hypothesis.

## 4. Exclude a large opposite shore

Assume H+G+M>=10 in a nonscalar candidate. At least one pure leaf omission must be low. Indeed, if both f and k omissions are high, all four invisible roots are simple. Each leaf projection sees exactly two of them. Since every eigenvector has nonzero L projection, the two independent pure leaf projections together see all four roots. Their visible sets are disjoint and their cyclic subspaces are orthogonal invariant planes containing f and k respectively. The R components of A f and A k are nonzero multiples of r and g respectively; as the planes are orthogonal and their L components have to lie along f and k respectively, this puts r in the first plane and g in the second. Orthogonality would imply r dot g=0, contradiction.

Choose a low leaf omission. If its exact row changes all three R types, section 2 gives a contradiction. Otherwise the row vanishes on its unique third type, since the other two have nonzero leading entries. Section 3 then forces the other leaf omission to be low and to change all three R types. Section 2 again contradicts total size >=10.

Therefore H+G+M<=8. All three type sizes are even and positive, so the only possibilities are (2,2,2) and the three permutations of (4,2,2). Along with the earlier leaf support theorem, any remaining 5c candidate has a pure leaf size pair (2,4),(4,2),(4,4) and one of these four triangular-shore profiles. Every exterior remains arbitrary.

## 5. Audit and next scope

The support bound counts only unique-response sites on R, so possible repeated responses on a size-two leaf do not enter the lower bound. At rank-six saturation the unseen eigenvector on the other leaf forces the disjoint extra support even if its vertices share a full response. The cyclic-plane argument uses identically zero full resolvent entry and symmetry, not cancellation of individual rational denominators with walk responses. It does not claim that all four roots are simple in a nonscalar invisible restriction: only the selected root of V outside W is simple on K. The high-high argument explicitly invokes simplicity only from the high hypothesis. The exact result is a new finite structural profile bound, not the closure of any remaining 5c family.

Credit [Stanić's rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488) rooted generalized cospectrality, [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) prior low-corank routes (retained proof unavailable), and [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), proposed distinct-full-response theorem searched again Dec 31 but full text unavailable. Possible overlap; no priority or validity claim. Retain on research pending consolidated review.
