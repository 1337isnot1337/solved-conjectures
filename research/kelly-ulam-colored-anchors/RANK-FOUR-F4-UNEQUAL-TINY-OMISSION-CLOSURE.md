# Tiny-leaf omissions close the entire F4 type 5f

30 December 2026. Restricted ordinary-deck theorem on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining unequal-leaf F4 cores, tiny-leaf omissions force the other R signed direction to have four sites in 6e, and exclude **the entire remaining large-l orientation of 5f**, including nonzero leaf coupling. Together with the earlier scalar, double-four and large-k exclusions, this closes all 5f. For 6e the R shore is now always precisely six sites; in the nonzero-coupling case every tiny-leaf matched card permutation is two triangles on that shore and involutions elsewhere. Graph order and unchanged exterior remain arbitrary. Self-audited; no independent review or priority claim. General reconstruction and 6e remain open.

## 1. Setup and the zero-coupling bound

Use [all-mixed decoupling](RANK-FOUR-F4-UNEQUAL-ALL-MIXED-DECOUPLING.md) and [the active R support theorem](RANK-FOUR-F4-UNEQUAL-ACTIVE-R-SUPPORT.md). Let x,y be the four-site and two-site leaves, respectively, with original opposite-shore directions r,r', original discrepancy x odot r+y odot r', and original midpoint F. We now have

    ||r||²=4, s=r+epsilon y, Hs=alpha s,
    h=r^T r'=2(b-alpha)epsilon.

Here H is adjacency off X=supp x, Hy=b y-r' with b=0 or -1, and epsilon is the integer in {-1,0,1} encoding the leaf coupling. The original invisible block has actions

    A x=a x-2epsilon y-2r,
    A y=-epsilon x+b y-r',
    F_R r=alpha r+epsilon r',
    F_R r'=gamma r+eta r'.

The midpoint R coefficients are integers (from the pure k and mixed row evaluations). In particular if h=0, symmetry of F_R implies 4 gamma=epsilon ||r'||². Both r and r' have even support at least four in the unresolved cases.

Suppose epsilon=0. Then h=0, and the original A itself splits into the two invariant planes span(x,r) and span(y,r'). At any tiny y omission v, use the original matching A_v to A'_v, not the tiny-leaf realignment (which would move v). The original resolvent difference row is a nonzero scalar times r'. The signed-cycle restriction forces all r' sites to be on one actual cycle C: if the pure r type exists its zero evaluation in r' forces the r coefficient to vanish; if pure r is absent (5f r=l), the pure r' type determines the r' coefficient in {0,1}, and both mixed evaluations force the r coefficient zero.

Two full regular orthogonal conjugators fixing v are Q_r Q_r' and Q_x Q_r', both rank two away from identity. Their relative factor negates precisely the unseen original x,r plane and fixes its complement. Its two roots are distinct since the cross coupling is nonzero; if one coincides with an active y,r' root it is visible doubled and cannot contribute to residual skew. At each unseen simple root the relative factor toggles determinant on the possible two-dimensional card-invisible eigenspace. Thus for residuals B_1,B_2 and actual permutation U one has

    rank(skew B_1)+rank(skew B_2)<=4,
    rank(skew U)<=4+rank(skew B_i), i=1,2,

just as in [the earlier double-four opposite support theorem](RANK-FOUR-F4-DOUBLE-FOUR-R-SUPPORT-CLOSURE.md), now with tiny y. In particular rank(skew U)<=6. At equality both residual skew ranks are two and N=range(U-U^T) contains x,r,r' by saturation with each conjugator. If the even r' size is at least eight, its eight-cycle would consume all six skew dimensions but cannot contain r' and the four disjoint x sites. If its size is six, at rank six a seven/eight-cycle also cannot contain all those at-least-ten sites; an exact six-cycle violates the separate parity-class sums of r' in N (three ±1 entries in each parity).

At rank four for r' size six, the unique non-involutory cycle is exactly that r' support. The second conjugator Q_x Q_r' preserves it and restricts to Q_r' there. The analytic six-cycle reflection lemma proved in the earlier support theorem gives rank(skew(Q_r' C))=4. For recall, on the five-dimensional nonconstant space the alternating parity vector pairs nontrivially with a balanced full six-sign vector (three entries per parity). Thus Q_r' C has no -1 eigenvector there, while its +1 eigenspace has dimension at most one by rank-one perturbation of C-I. Orthogonality in odd dimension forces one +1 and two nonreal pairs, giving skew rank four. Hence B_2 has skew rank at least four, B_1 is symmetric, and rank-four saturation with B_1 puts r' in N, the same parity contradiction. Lower skew rank cannot accommodate a six-cycle.

This proves ||r'||²<=4 for epsilon=0, hence equality. In 5f with r=l, r'=k contains the four mixed r sites plus the nonempty pure k type, so this case is excluded. In 6e, the earlier overlap parity and ||r||²=4 show the mixed types have one site each, pure r has two sites, and now pure r' has two as well.

## 2. Nonzero coupling makes every tiny omission fully visible

Suppose epsilon is nonzero. By all-mixed decoupling, original K splits orthogonally into the active invariant plane span(x,s) and the other two-dimensional invariant plane W supported off x. At a y site v, the full invisible projection is a nonzero multiple of y. It sees both distinct roots of the active plane: y pairs nontrivially with s and is perpendicular to x, and both active eigenvectors have nonzero s component by cross-block coupling. Both W eigenvectors have nonzero y component, since every original invisible eigenspace injects into the original L shore span(x,y) and W has no x component. In particular W has two distinct roots. Thus y sees both W roots too, including any coincidence with the active roots. Every invisible root is visible, and the repeated roots (if any) have multiplicity two and visible evaluation.

Use the original Q_R conjugator negating R and fixing v. The residual B=Q_R U on the card is symmetric: every card-invisible eigenspace has dimension at most one by the earlier apex dimension bound (a visible original root loses one dimension, and non-original roots have at most one). Consequently

    rank(skew U)<=4.

At a tiny omission every changed R site has unique full walk response. In 6e no two-site signed direction exists on R; in 5f the only possible repeated pair would be a two-site l support, already excluded. The leading difference row changes every r' site, so all must lie on non-involutory cycles. Their union has at most eight sites, hence ||r'||²<=8. At skew rank four, saturation puts R into N, requires every R site to occur on that cycle union, and

    Q_R U Q_R=U^T.

Thus Q_R commutes with S=U+U^T and anticommutes with U-U^T. On N, the two-dimensional negated space R is S-invariant; on any separate two-dimensional frequency plane distinguished by its S eigenvalue it has exactly one negated line, since the invertible skew exchanges the positive and negative eigenspaces there.

In 6e the R overlap is two (one site of each mixed type), giving h=0; since epsilon is nonzero, alpha=b and 4 gamma=epsilon ||r'||² implies the latter is a multiple of four. If it were eight, R would have ten sites (two pure r in addition to all r' sites). Eight changed r' sites force rank four, whose saturation would put all ten R sites in a cycle union of size at most eight. Contradiction. Thus ||r'||²=4 also for 6e with nonzero coupling, and R is again exactly six sites.

## 3. The last 5f sizes require two four-cycles and zero overlap

In the remaining 5f orientation r=l and r'=k, r has four mixed sites and r' contains all R sites. There are at least six r' sites (nonempty pure k of even size), so the only possible sizes from section 2 are six and eight. At a tiny omission rank(skew U)=4, and N contains R. Thus r' is nonzero everywhere on R and lies in N.

If the actual non-involutory part is a single cycle, it must be a six-cycle with all six r' sites and no extras; its signed parity sums cannot vanish. Two triangles of total size six are also impossible, since each would have three nonzero r' entries whose sum cannot vanish.

If there is a triangle and a four-cycle, their skew planes have distinct eigenvalues -1 and 0 for S. The S-invariance of R then implies the separate cycle restrictions of r' belong to R: each restriction is the spectral projection of r' onto that plane because r' lies in N. Both restrictions are nonempty (six or more signed sites cannot fit one cycle). But in 5f the signed restriction of k to any subset, if it belongs to span(k,l), is either all k or zero: the nonempty pure k type forces its k coefficient 0 or 1, and the two mixed types force the l coefficient zero. Contradiction.

It follows that U has two four-cycles. Each of their parity classes contains either zero or two nonzero entries of r, with opposite signs when nonzero. Thus the four r sites either are all in one cycle or split two per cycle. Since r' is nonzero wherever r is, in the split case each r pair on one parity has opposite r' signs too (r' lies in N). The ratio r'/r is constant on each such pair. Both mixed types are present, so the two ratios oppose, making h=0. In the all-four case the two sign vectors restricted to that cycle are balanced on parity classes. They cannot be proportional since both mixed types occur there. The three balanced sign lines on four sites are mutually perpendicular, so their pairing on that cycle is zero, again h=0.

Hence alpha=b and 4 gamma=epsilon ||r'||², with integer gamma. This excludes size six because epsilon is ±1. For size eight it remains to exclude exactly two four-cycles containing all eight R sites and no passive extra.

## 4. The last size-eight 5f branch is impossible by an internal diagonal gap

On the two exact four-cycles U acts as a quarter-turn on N. Its anticommutation with Q_R on that space gives U R perpendicular to R. More explicitly on N, U^T=-U and Q_R U Q_R=-U, so U sends the negative eigenspace R onto the positive eigenspace.

Suppose first the four r sites all lie on one cycle. On that cycle r and the restriction of r' are nonproportional balanced sign vectors, both in the quarter-turn plane; they are perpendicular. The quarter-turn therefore sends the r' restriction to ±r. As r is zero on the other cycle, r^T U r' is then ±4, contradicting U R perpendicular to R.

Thus r splits across the cycles. Write r=r_1+r_2 for its two signed restrictions, each supported on two opposite-parity-class positions in the following precise sense: the two positions have the same parity (are antipodal in their four-cycle), and their signs oppose. Each has squared norm two. On those positions the ratio r'_i/r_i is a constant sigma_i equal to ±1 for that cycle; as both mixed types occur, sigma_1=-sigma_2. Hence

    r_i^T r'=2 sigma_i   (i=1,2).

Here r_i denotes the vector on cycle i, not a scalar coordinate. Let H_R be the induced adjacency on the eight R sites. It is unchanged between A and A', and U maps these sites to themselves, so H_R commutes with the two-four-cycle permutation. In particular its restriction to either four-cycle is a circulant simple adjacency. Its action on the normalized quarter-turn sign pattern r_i within that four-cycle has eigenvalue a_i equal to minus the opposite-edge bit, hence a_i in {0,-1}: the adjacent neighbors' contributions cancel, leaving just the possible opposite neighbor. The full action on R is F_R r=alpha r+epsilon r', since F_R is precisely the induced block restricted to the invariant signed R plane.

Pair this last identity with each r_i. By symmetry the cross term r_1^T H_R r_2 has the same value in the two pairings, and ||r_i||²=2. This gives

    a_1+(r_1^T H_R r_2)/2=alpha+epsilon sigma_1,
    a_2+(r_1^T H_R r_2)/2=alpha+epsilon sigma_2.

Subtract to obtain a_1-a_2=epsilon(sigma_1-sigma_2)=±2. Impossible since both internal eigenvalues are 0 or -1. This excludes size eight analytically.

The entire last 5f orientation with nonzero epsilon is therefore excluded. A direct exploratory exact check of the normalized eight-site two-four-cycle configurations also found no compatible local induced adjacency; the displayed diagonal-gap contradiction replaces that enumeration and does not depend on graph order.

## 5. The remaining 6e nonzero-coupling motions are two triangles

Here r,r' have norm squared four, h=0, alpha=b, gamma=epsilon. The six R sites (one of each mixed and two of each pure type) all have unique full responses. At a tiny omission the original full resolvent discrepancy row has a nonzero coefficient at every R site: the leading adjacency difference gives r' on its four sites, and the next term gives the remaining two pure r sites as well. Indeed the R component of A² y is

    (A² y)_R=(2epsilon-gamma)r-(b+eta)r'
              =epsilon r-(b+eta)r',

using the full actions from section 1. Since Q_R negates R while fixing y and the full walk space, these give the corresponding nonzero rational row entries of E'-E. Thus rank(skew U)=4 and N contains R, all six sites on non-involutory cycles.

One possibility is a six-cycle precisely on R. Normalize so that the two signed lines on R are

    l=(1,1,-1,-1,0,0), k=(1,-1,0,0,1,-1)

in mixed+,mixed-,pure l pair,pure k pair order, with r equal to one of these two lines. The normalization is possible because the two mixed signs agree for one line and oppose for the other. By the [exact six-cycle reflection certificate](RANK-FOUR-F4-SIX-COLLAR-SKEW-LIFTING.md), section 3 (same Q_R=Q_l Q_k), the only six-cycle orientations making Q_R C symmetric are (0,2,5,1,3,4), (0,3,5,1,2,4) and their reverses. In each of these cycles l has period three and zero sum over one period, while k is anti-periodic after three steps and has zero alternating pairing. Thus S l=-l and S k=k; they are distinct frequency lines for S=C+C^T. Since U_R commutes with the unchanged induced R adjacency H_R, so does S. It follows H_R cannot have a coupling between these lines. This contradicts epsilon nonzero.

A triangle and four-cycle is impossible by the same distinct-S-eigenvalue restriction argument as in section 3: both r and r' restrictions to each cycle would be in R and hence either the whole line or zero (each has a pure opposite type). Their overlap means both full lines would be on the same cycle, too many sites.

Two four-cycles are also impossible. In this case U R is perpendicular to R as in section 4. If r has all four sites in one cycle, the two r' sites shared with it have to be an antipodal opposite-sign pair (separate parity sums). On that parity r also has opposite signs, and U maps that signed pair of r' to the other parity, where r again has opposite signs. Thus r^T U r'=±2, impossible. The identical argument exchanges r,r' if r' is supported wholly on one cycle. Otherwise both split two per cycle, each pair occupying a parity class. In each cycle the overlap of the two pairs is either zero or two. Total overlap two therefore forces one shared pair, with nonzero pairing ±2 (both signs opposite within that pair), contradicting h=0.

The only remaining pattern is exactly two three-cycles covering all R sites, with other motions involutions. Each triangle must contain one mixed, one pure r and one pure r' site: each of r and r' is nonzero twice per triangle by zero cycle sums, and their overlap is two. These triangle motions are not yet excluded.

## 6. Audit and exact scope

In the zero-coupling argument no coprimality of the two original spectra is assuming; a shared root is visible doubled and cannot produce skew, which only lowers the residual bound. At nonzero coupling the tiny omitted direction sees every distinct root, explicitly using injectivity of W eigenvectors' original L projection. The exact rank-four saturation and symmetric residual are used only at cards whose changed sites force rank four. The signed restriction inference for each different-frequency cycle uses S-invariance of R after that saturation. For the last size-eight 5f case the common cross term cancels by symmetry of the induced R adjacency, with equal r_i squared norms two; the diagonal-gap contradiction does not rely on the exploratory enumeration. In 6e the resolvent row change on pure r is from the next Laurent coefficient rather than assumed from the leading discrepancy. The six-cycle certificate is copied only at exactly its normal form and actual six-cycle. The two-four parity argument retains the unchanged participants and checks both support distributions.

Combined with the prior [complete double-four closure](RANK-FOUR-F4-DOUBLE-FOUR-SIX-COLLAR-CLOSURE.md), scalar and [large-k orientation closure](RANK-FOUR-F4-UNEQUAL-ACTIVE-R-SUPPORT.md), this excludes all 5f. For 6e only unequal leaves, R six sites, and the two possibilities epsilon=0 or epsilon=±1 (the latter restricted to two-triangle motions at tiny omissions) remain. General walk-corank-four reconstruction and unrestricted Kelly–Ulam are open.

Credit [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas prior low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained argument inaccessible), [Wang–Wen–Guo rooted generalized cospectrality](https://arxiv.org/abs/2408.02488), and [Shabbir's GM switching note](https://amessbee.github.io/reconstruct/) (author summary accessible, linked full source unavailable). Renewed queries also surfaced [Farrugia's walk-corank-two classification](https://arxiv.org/abs/2612.33579), which addresses walk matrices rather than this ordinary-deck structural case. [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed abstract remains accessible, full manuscript unavailable; unequal branches have repeated walk responses, outside advertised distinct-response scope. No exact prior 5f closure located in bounded review, no priority guarantee. Self-audited only, no independent review or formal verification. Retain on research.
