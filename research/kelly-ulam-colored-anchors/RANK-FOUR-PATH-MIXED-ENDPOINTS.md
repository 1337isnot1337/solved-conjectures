# Mixed endpoint path: vanishing cross response and split-pencil reduction

31 December 2026. Restricted progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), not a completed reconstruction theorem. At walk corank four with full-rank aligned discrepancy, consider the remaining connected four-type path with both shores mixed and their two large types nonadjacent. The nonzero large-endpoint cross-response branch has a forced degree-band alternative. The zero branch forces complementary invariant two-planes and sixteen possible integer coefficient profiles, up to the signed convention below. The arbitrary exterior and actual-card extension are not resolved.

## 1. Degree-band restriction for nonzero endpoint cross response

Use the [path shore bound](RANK-FOUR-PATH-SHORE-BOUND.md). Take separate balanced signed indicators x,w of size four, y,z of size two, with shores (x,y),(w,z). Choose their signs so the discrepancy is

    D = x odot z + y odot z + y odot w.

Here u odot v denotes u v^T + v u^T. Write A for the first adjacency matrix, K for its four-dimensional non-main space and R(Z) for the resolvent of A restricted to K. The midpoint is shore-preserving. Thus A on K has invertible cross block. The source projection of every invisible eigenspace is injective on either shore. As before, a high type has exactly two unseen simple invisible roots and hence sees precisely two of four distinct roots. A low type has at most one unseen simple root.

The [mixed-cycle low-omission analysis](RANK-FOUR-UNBALANCED-C4-BOTH-MIXED-CLOSURE.md), section 2 through its skew/parity argument, does not require nonzero leading adjacency discrepancy. It requires only a nonzero full rational cross row on the large target after realigning the tiny target by its literal transposition. Its conclusion before the degree-normalization paragraph is that the four large target sites form an actual four-cycle and their signed indicator lies in the skew plane of that cycle. Indeed the support-count and six-cycle parity proof uses only the disjoint sizes, rank-one realignment, and the original unseen eigenvector having nonzero other-source and target projections. We use this weaker local conclusion when the leading cross adjacency entry is zero.

Every adjacent pair of types cannot both be high: if their two-root sets meet in one simple root, orthogonality of the inputs fails; if disjoint, their nonzero adjacency coupling fails; if equal, the two directions span an invariant plane, but one of the adjacent types is internal, with an additional nonzero cross coupling. This uses the same invariant-plane argument as the previous path bound.

Suppose now <x,R(Z) w> is not identically zero. If x and w were both high their visible sets could not meet in one root; disjoint sets would give zero cross resolvent; equal sets would make span(x,w) invariant, contradicting the cross coupling of x to z. Thus at least one is low, say x. After the literal transposition on z in the new parent, the partner reflects exactly w. At an x omission the nonzero rational difference changes exactly the four unique-response w sites. The just-stated low-omission lemma gives an actual four-cycle on w.

Crucially, the leading adjacency discrepancy between x and w is zero. The literal z transposition does not move either large type. Hence every w site has the same old and new local degree at this omission, and its cycle preserves that degree. All four w sites therefore have one common local degree. For the next conclusion we need the full degrees, not just this local degree. For every x omission the same argument gives a single common local degree on w (the rational row is nonzero at every x site and all are low). For w sites i,j,

    deg(i)-deg(j) = A_{vi}-A_{vj}  for every v in supp(x).

If the difference is +1 or -1, the two columns on x must be respectively all-one and all-zero. Such a difference is compatible with equal local degrees. There can be at most two full degree bands and, as shown by the incident y omission's degree histogram, each band is signed-balanced. Thus in the two-band case each has two sites; every high site is joined to all x sites, and every low site to none.

This establishes the following valid alternative. If <x,R(Z) w> is nonzero, at least one large endpoint is low. Its opposite endpoint has either one degree band, or two adjacent signed-balanced degree bands with every x site joined to both high-band w sites and neither low-band w site. If the former occurs, the internal incident y must be high, because at a low y omission the nonzero leading row forces two adjacent full degree bands by the low-omission degree-normalization proof. Then w must be low, giving the reverse alternative. If both endpoints have a single band, both internal directions are high, contradicting adjacency. The two-band alternatives require further work.

## 2. Exact split-pencil reduction in the zero-cross-response branch

Assume <x,R(Z) w> is identically zero. By expansion at infinity, every <A^i x,A^j w> vanishes. Thus the cyclic subspaces V=cyc(x) and W=cyc(w) are orthogonal, and each has dimension at least two by the invertible cross block. They are complementary invariant two-planes.

Use unnormalized indicators. Since the within-shore midpoint preserves each shore and the cross coefficient of A is -D/2 in normalized vertex coordinates, its action on the four indicators is

    A x = d x + b y - 2 z,
    A y = (b/2) x + a y - z - w,
    A w = k w + f z - 2 y,
    A z = (f/2) w + e z - x - y.

The coefficients d,k are integers. The coefficients a,e belong to {0,-1}: on a size-two signed type its own induced adjacency acts by zero or minus one. Also b,f belong to {-2,0,2}, since each x site sees a signed sum of the two y entries in {-1,0,1}, and symmetrically for w,z.

Orthogonality of Ax and Aw gives b+f=0. Invariance of V=span(x,b y-2z) gives

    2 b(a-e)=b^2-4.

Indeed A(b y-2z) has no w component after f=-b, and its y,z coefficients are ba+2 and -b-2e. In particular b cannot be zero; write b=2 eps, f=-2 eps, eps in {+1,-1}. The displayed identity gives a=e. In the bases (x,z-eps y) and (w,y+eps z) the two invariant planes have the action

    A x = d x - 2(z-eps y),
    A(z-eps y) = -2x + (a+eps)(z-eps y),
    A w = k w - 2(y+eps z),
    A(y+eps z) = -2w + (a-eps)(y+eps z).

Both bases consist of orthogonal length-two vectors, so these are symmetric two-by-two matrices. Their off-diagonal entries are nonzero. The directions y and z each have nonzero projections on the second direction of both planes, so both see every invisible root, even if a root is shared. Consequently b(y)=b(z)=0 in the unseen-root notation.

At a z omission realign y by its literal transposition, reflecting exactly x. The leading adjacency change on x is nonzero. The low-omission lemma gives an actual four-cycle on x with x in its skew plane. Likewise a y omission gives the corresponding cycle on w. Their local induced adjacencies do not change under their signed reflection (A preserves the signed line on each induced block). Hence each induced four-site graph admits the four-cycle rotation as an automorphism. A simple graph invariant under a cyclic permutation of four sites consists of any subset of the two edge orbits: the cycle edges and the opposite-pair matching. The signed indicator, which has opposite signs at opposite sites in the cycle's skew plane, is an eigenvector with eigenvalue 0 from the cycle edges and -1 from the opposite matching if present. Thus d,k belong to {0,-1}. This leaves exactly sixteen necessary coefficient tuples (eps,a,d,k), without any assertion that they extend to equal ordinary decks.

## 3. Scope and audit

The cross response here is the restriction to K, not the full entry of the vertex resolvent. The nonzero branch gives a precise degree-band obstruction, but equal local degrees do not alone imply equal full degrees, as explicitly checked in section 1. In the zero branch no assumption of simple global spectrum is needed: repeated roots of the two invariant pencils remain visible on each tiny internal direction. The coefficient arithmetic uses the unnormalized indicator lengths (four and two sites), and the two-plane bases have equal lengths. These arguments are uniform over arbitrary unchanged exterior and parent order. Neither branch is a complete ordinary reconstruction proof.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), the earlier campaign's paired-card line and skew support methods, and [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) for its low-corank framework (retained proof inaccessible). [Rutz](https://aixiv.online/abs/2612.12018) proposes a distinct-walk-sequence result; abstract only available here, no priority or validity conclusion. Written self-audit only; retain on research.
