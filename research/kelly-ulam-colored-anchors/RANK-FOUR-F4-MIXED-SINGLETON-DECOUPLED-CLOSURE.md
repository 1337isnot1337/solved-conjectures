# The decoupled mixed-singleton 5f branch reconstructs

29 December 2026. Restricted ordinary-deck theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). At common walk corank four and rank-four discrepancy of F4 type 5f, the case of a two-site mixed support l and zero f-g midpoint coupling reconstructs, irrespective of the other support sizes or invisible-spectrum multiplicities. Together with the [coupled branch closure](RANK-FOUR-F4-DOUBLE-LEAF-COUPLED-CLOSURE.md), this closes **every 5f case with l of size two**, without a scalar-pencil assumption. Larger mixed supports and other nonscalar cores remain open. Self-audited, no independent review, formal verification or priority claim.

## 1. Cancel one dyad by a literal swap

Use the notation and midpoint theorem of [mixed-singleton closure](RANK-FOUR-F4-MIXED-SINGLETON-CLOSURE.md). The common invisible space K=span(f,g,l,k) has these four mutually perpendicular signed columns. The signed pure leaves f and g have disjoint supports from each other and from the right shore. The right-shore types are pure k and the two mixed types l±k; l has exactly two sites i,j, one of each mixed type. Their l signs are opposite and k signs equal. Thus l is orthogonal to k, and l=e_i-e_j up to sign. In particular f,g,l,k are balanced.

The aligned full discrepancy is D=A'-A=f odot l+g odot k, where x odot y=xy^T+yx^T. The midpoint F=(A+A')/2 preserves span(f,g) and span(l,k); it is diagonal on the latter because of the two-site mixed eigenline. Assume zero midpoint f-g coupling. Then F is diagonal in the entire orthogonal signed basis and A,A' preserve the two perpendicular planes

    V1=span(f,l),     V2=span(g,k),

as well as their common walk space M=K-perpendicular. The two matrices agree on M.

For an indicated signed vector x, write Q_x for the reflection negating x and fixing its orthogonal complement. Q_l is the literal transposition of i,j. Since the full right-shore reflection Q_l Q_k conjugates A to A', after that literal transposition,

    A_2=Q_l A' Q_l=Q_k A Q_k,
    A_2-A=g odot k.

These are simple adjacency matrices. The first plane V1 is now unchanged; on V2 just the off-diagonal term changes sign. This realignment is useful even if f and g both have large support. It does not require the other signed reflection to be literal.

Let E=(zI-A)^(-1), E_2=(zI-A_2)^(-1) be the full rational resolvents. Denote by p_2(z) the common monic characteristic quadratic on V2 (they are orthogonally conjugate there). The two-by-two Cayley–Hamilton resolvent formula implies exactly

    E_2-E=(g odot k)/p_2(z).

Indeed they agree on M and V1, and for a matrix on V2 with characteristic polynomial z²-sz+t its resolvent is ((z-s)I+A|V2)/p_2. There is no hypothesis that the quadratics on V1 and V2 coincide or have disjoint roots. In particular the entire full diagonal resolvent agrees label by label, because g and k have disjoint coordinate supports. Full ones-responses also agree (the reflection fixes M pointwise). This justifies the aligned diagonal comparison even at the two mixed sites after swapping l, which could fail without zero coupling.

## 2. One changed cycle must contain all right-shore sites

Choose any omitted site v on the nonempty g leaf. The literal Q_l fixes it, so the original card matching supplies a true isomorphism between A-v and A_2-v at these same labels. At this omission the rational paired-point method applies. For clarity write a_i=E_ii, lambda_i=(E 1)_i and

    s_i=lambda_i/lambda_v,  t_i=E_vi/a_v,
    r_i=s_i-t_i,  w_i=a_i/a_v+s_i²-2s_i t_i.

The old and new paired points (r_i,w_i), for all survivors, have equal multisets by the card inverse identities and the ordinary card isomorphism. Here a_i,a_v,lambda_i,lambda_v agree between parents as established above. The differences at any survivor i are

    delta r_i=-(E_2-E)_vi/a_v,
    delta w_i=-2 lambda_i (E_2-E)_vi/(lambda_v a_v).

The resolvent formula gives the exact changed support Z=supp k, with the common multiplier g_v/p_2 at every i in Z. Unchanged paired points outside Z can be removed as matching multisets, and we may match the old and new pairs by some permutation of Z alone. This is a matching of rational pairs, not an assertion that the compressed permutation is a graph isomorphism. Existence follows by multiset cancellation, including multiplicities.

For any cycle C of that permutation, summing its matched second coordinates gives

    sum_{i in C} k_i lambda_i=0.

Indeed the common rational coefficient is nonzero and cancels. By Laurent expansion of the full ones-responses, the vector equal to k on C and zero elsewhere belongs to K. It is supported on the right shore alone, so lies in span(l,k). Write it as alpha l+beta k.

The pure k type is nonempty, so evaluating on any pure k site forces beta in {0,1}. At the two mixed sites, the ratio l_i/k_i has opposite unit signs. The corresponding coefficients beta+alpha and beta-alpha must each lie in {0,1}. If beta=0, both nonnegative imply alpha=0; if beta=1, both at most one imply alpha=0. Thus the only signed restrictions of k in K are zero and all of k. Every nonempty matching cycle must contain **all** of Z. In particular every permissible matching of the changed rational points is one single cycle.

## 3. The two identical old points split that cycle

We now prove that the two mixed sites i,j in Z have identical old paired points at this g omission v.

Their full walk responses agree since e_i-e_j is a multiple of l in K. In particular their projections to M agree. On the invisible planes, their orthogonal projections are

    proj_V1 e_i = (l_i/||l||²) l,       proj_V1 e_j = -(l_i/||l||²) l,
    proj_V2 e_i = (k_i/||k||²) k = proj_V2 e_j,

because f,g vanish on the mixed sites and k_i=k_j. The old E preserves M,V1,V2 by invariance of those perpendicular subspaces. Its diagonal entries a_i,a_j therefore agree: the two V1 projections are opposites so their quadratic forms agree, and the M and V2 projections coincide. No assertion about the individual eigenvalues on either plane is needed.

The omitted site v on g has projection to V1 zero. Since E preserves the planes, the V1 components above do not contribute to E_vi or E_vj; the equal M and V2 projections prove E_vi=E_vj. Hence the displayed formulas for r_i,w_i give identical old pairs at i,j.

Take the necessarily single-cycle matching of changed pairs from section 2, viewed as a bijection from old labels to new labels. Exchanging the two images of i,j preserves the matching of rational pairs because the two old pairs are identical. In permutation cycle notation, transposing two distinct domain images in the same cycle splits that cycle into two nonempty cycles. If either resulting cycle had length one, that itself is a prohibited matching of a changed point to its own different new value, so it cannot rescue the construction. More directly, the signed-restriction argument of section 2 applies to every nonempty matching cycle, without excluding length one in advance. Each of the two new cycles is a proper nonempty subset of Z, contradiction.

This proves that no aligned discrepancy can survive in the zero-coupling l2 branch. It works for arbitrary f,g and k sizes permitted by the template, with no skew-rank estimate or new finite check.

## 4. Scope and audit

The first literal swap is only Q_l, which fixes the g deletion label used in the proof. The independent planes are obtained from diagonal midpoint on both shores; no common scalar quadratic on all of K is assumed. The full diagonal equality after realignment follows from the explicit rank-two pencil supported on the disjoint g,k vectors. The identical old points at the mixed pair use the separate-plane orthogonal projections; this is necessary because l and k overlap on their two mixed sites. Multiset cancellation of unchanged pairs is valid even if some of their rational values equal values at changed sites, and the new matching after swapping images need not be a literal card permutation. Its only required property is equality of exact rational pairs. The signed restriction argument holds for every matching, and splitting at identical pairs is wholly algebraic.

Combining this branch with [all nonzero-coupling l2 cases](RANK-FOUR-F4-DOUBLE-LEAF-COUPLED-CLOSURE.md) gives reconstruction for the entire mixed-singleton 5f core, not for larger mixed support. All scalar 5f cases were already closed. General Kelly–Ulam and corank-four reconstruction remain open.

Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), Theorem 4.3; earlier [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) low-corank routes credited, full retained proof unavailable. Renewed Rutz [aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed abstract only and DataCite DOI endpoint unavailable; this proof depends on repeated walk responses, outside its advertised all-distinct scope. No priority or validity claim from an unavailable manuscript. Prior archive searches documented in the coupled proofs. Self-audited only; retain on research pending independent review.
