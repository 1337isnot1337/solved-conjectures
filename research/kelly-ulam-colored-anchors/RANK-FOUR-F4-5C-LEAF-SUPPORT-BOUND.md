# Four-site bound on both leaves of the 5c reflection core

30 December 2026. Restricted ordinary-deck progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For common walk corank four, rank-four discrepancy and F4:01346 (5c), every nonisomorphic candidate has leaf sizes (2,4), (4,2) or (4,4), even in the nonscalar pencil. The (2,2) case is literal isomorphism. This is a uniform structural reduction, with arbitrary graph order and exterior, not a full reconstruction theorem. Written self-audit; no independent review/formal verification or priority claim.

## 1. General two-shore setup

Use the geometry and parity of [the scalar 5c closure](RANK-FOUR-F4-5C-SCALAR-CLOSURE.md), section 1 before the scalar assumption. In particular K=L plus R orthogonally, with L=span(f,k), R=span(h,g), r=h-g, D=f odot r+k odot g, F preserving the shores. The two pure leaf vectors f,k have signed balanced disjoint supports, and the cross block of A is invertible. Reflecting either shore conjugates A to A'. No eigenvalue multiplicity assumption is made here.

Let u_v=P_K e_v for an active omitted site v on R. Each invisible eigenspace projects injectively into each shore, so has dimension at most two, and any doubled root is visible at v. Moreover u_v sees at least two distinct roots: no nonzero vector in R can be an eigenvector because the cross block is invertible. If b(v) counts unseen simple invisible roots, b(v)≤2. The apex bound and actual survivor permutation factorization with q=Q_L give rank(U-U^T)≤4+2b(v). The [ten unique changed sites lemma](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md), section 2, applies unchanged: if at least ten individually unique-response L sites change at an R omission, b(v)=2. Its proof only uses these two-shore properties, the nonzero surviving R component of an invisible unseen eigenvector, skew rank saturation, and the quarter-turn compression at equality. It does not require two mixed types. A site of either pure leaf of size at least four has a globally unique response because e_i-e_j cannot belong to K.

Let H,G,M be the three R type sizes as before. In basis h,g the Gram matrix is

    J=[H+M, M; M, G+M].

For site projections multiplied by their actual signed row signs, denote u_H,u_G,u_M with eval pairs (1,0),(0,1),(1,1). Their inner products are the corresponding dual-coordinate products with J^(-1). In particular

    <u_H,u_G>=-M/det J ≠ 0,
    <u_G,u_M>= H/det J ≠ 0.

Both pairs are independent. This nonorthogonality differs from the possible orthogonal mixed pairs in the earlier 6e geometry.

## 2. One tiny leaf

If both leaves are size two, literal transpositions of both conjugate A to A'. Suppose instead y is tiny and the other leaf x has size at least six. Literally transpose y in A', obtaining A''=Q_x A Q_x; D''=x odot (l+epsilon y) where l=r for x=f or l=g for x=k and epsilon in {-1,0,1}. This is the realignment of [the four-site support proof](RANK-FOUR-F4-LEAF-FOUR-SITE-BOUND.md), sections 1–3. It uses no scalar assumption.

At every R omission where l is nonzero, the exact resolvent row difference after realignment is a nonzero rational multiple of x, because Q_x negates the pure x line and fixes its complement, and the leading adjacency entry is nonzero. The actual card still matches because the tiny transposition fixes the omitted site. The signed-restriction cycle argument forces all x sites into one actual cycle. The rank-one conjugator q=Q_x gives skew rank at most 2+2b(v). If x has size at least eight this forces b(v)=2. If x has size six and b(v)≤1, skew rank must be four, the actual cycle exactly six, and no other non-involutory cycle. Saturation would then put the entire skew range of the rank-two commuting residual inside those x sites. That range contains the unseen simple original invisible eigenvector restricted to survivors, with nonzero surviving R component, a contradiction. Thus b(v)=2 in every active l type.

For x=f, this holds at u_H and u_G; for x=k, at u_G and u_M. Two independent R projections with b=2 see precisely two roots each of four simple invisible roots, and every eigenvector is visible at least once by injectivity of its R projection. Their visible root sets are disjoint. Hence the two omitted projections are perpendicular, contrary to the explicit products in section 1. No leaf of size at least six is possible when the other is tiny.

## 3. Neither large leaf can exceed four

Suppose both leaves have size at least four and their total exceeds eight, so the total is at least ten. At a pure g omission all these sites change (D e_v is a signed -f+k), with globally unique responses. The ten-site lemma forces b(v)=2. Take u_G as in section 1. The invisible spectrum has four simple roots, exactly two visible at u_G, and their invariant plane V contains u_G. The other invariant plane V_perp consists of the two unseen eigenlines.

All eigenvectors have nonzero projection on both shores. In V, the two L projections are collinear, since a nonzero linear combination of these eigenvectors equals u_G in R, and both coefficients in that combination are nonzero. Their common direction is w=-f+k: the L component of A u_G is -D u_G/2, a nonzero multiple of w. Each of the two eigenvectors in V thus has nonzero L entries throughout both leaves. This does NOT assume that V splits as a sum of an R line and an L line; only its L projection has rank one.

Now choose a pure h omission u_H. It sees each of the two invisible roots in V_perp: their nonzero R projections are perpendicular to u_G, so proportional to the unique perpendicular R direction, which has nonzero inner product with u_H by independence. Also u_H sees at least one root of V, since <u_H,u_G>≠0. Therefore b(H)≤1.

But choose a root theta in V visible at u_H, with unit eigenvector phi. The primed eigenvector is Q_L phi, and the resolvent-difference residue at theta on K is (Q_L phi)(Q_L phi)^T-phi phi^T. At the h omission its column is a nonzero scalar multiple of the L projection of phi, namely a multiple of w. Even if theta occurs in the unchanged walk space, those contributions cancel in the difference. Thus the exact resolvent row difference at h is nonzero at every pure leaf site (a nonzero residue cannot cancel against another root). All ten or more unique L sites change at this omission as well. Applying the same ten-site lemma forces b(H)=2, a contradiction.

Therefore both large leaves must have size four. Combined with section 2, this proves the stated support theorem.

## 4. Audit and boundary

The pure h transfer uses one simple visible root's nonzero residue on each leaf, not an assumption that every h discrepancy coefficient has the same rational factor. The orthogonal reflection exists because of midpoint invariance, and simple primed eigenvectors are its images. Neither the transfer nor the two-root nonorthogonality requires scalarity or a separation of all four eigenlines into one-dimensional shore intersections. The scalar branch is already closed by the preceding proof. On the nonscalar branch the (2,4), (4,2) and (4,4) leaves remain; the sizes of R types and graph exterior are not yet bounded here.

Source attribution: [Stanić rank-four classification](https://amc-journal.eu/index.php/amc/article/download/3666/2272), Figure 1; [ProofAtlas low-corank research](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/), retained proof inaccessible. Renewed Dec 30 source search again found [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), full manuscript unavailable; distinct-response cases potentially overlap, repeated tiny leaf cases are outside the advertised hypothesis. No full validity or priority conclusion. Keep on research, pending independent review.
