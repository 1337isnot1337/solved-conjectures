# Opposite-shore four-site bound and closure of double-four 5f

30 December 2026. Restricted ordinary-deck result on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the remaining decoupled F4 cores 6e and 5f with both leaf supports four, each opposite-shore signed direction also has exactly four sites. This **excludes the entire double-four 5f branch**, because its mixed support already has at least four sites and its pure k type is nonempty. In 6e it reduces the remaining double-four branch to precisely six opposite-shore sites with two pure l, two pure k, and one of each mixed type. The argument is analytic and holds for arbitrary graph order and unchanged exterior. Self-audited; no independent review or priority claim. Unequal-leaf cases and the six-site 6e remainder remain open, as does general Kelly–Ulam.

## 1. Two conjugators at a leaf omission

Use [the mixed-moment decoupling](RANK-FOUR-F4-DOUBLE-FOUR-MIXED-MOMENT-DECOUPLING.md) and [coprime and pure-skew theorem](RANK-FOUR-F4-DECOUPLED-COPRIME-AND-PURE-SKEW.md). All remaining double-four cases have mutually perpendicular signed directions f,g,l,k, both f,g supported on four sites, diagonal midpoint F, and D=A'-A=f odot l+g odot k. Their two invisible planes span(f,l) and span(g,k), with coprime quadratic spectra. Put L0=||l||², K0=||k||², both positive even and at least four in the unresolved cases (5f l2 was already closed).

Let v be any site on the g leaf. Its projected invisible direction is on g, so it sees exactly the two simple roots of the g,k plane, and the two distinct simple roots of the f,l plane are unseen at v. Write Q_x for the regular orthogonal reflection negating x. Both full matrices

    Q_l Q_k,   Q_f Q_k

conjugate A to A' because each negates precisely one line in each decoupled plane and preserves the diagonal midpoint. They fix e_v. On the survivor coordinates let their restrictions be q_1,q_2, and for an actual matched card permutation U satisfying A'_v=U A_v U^T put B_i=q_i U. The product B_2=(Q_f Q_l)_card B_1 commutes with the old card and fixes its walk space, as does each B_i. The factor Q_f Q_l is -I on the surviving original f,l plane and identity on its perpendicular complement. On each of the two possible enlarged two-dimensional invisible-card eigenspaces at the unseen roots, it acts as a reflection: it negates the corresponding surviving original unseen eigenvector, and fixes the line orthogonal to that vector. The other original unseen eigenvector belongs to the other distinct root.

As in the two-conjugator pure-card proof, the apex dimension bound gives at most two invisible-card dimensions at each unseen simple root, and at most one at all others. On each two-dimensional block the two residual determinants have opposite sign, so at most one residual has nonzero skew rank (an orthogonal plane reflection is symmetric; a rotation has skew rank at most two). Hence

    rank(B_1-B_1^T)+rank(B_2-B_2^T)<=4.

Both q_i have rank two away from identity. Their separate skew expansions give

    rank(U-U^T)<=4+rank(B_i-B_i^T)    for i=1,2.

Thus the actual permutation has skew rank at most six. At equality six both residual skew ranks are two and both expansions saturate. In particular the skew range N of U must contain both negated spaces

    span(l,k) and span(f,k),

so it contains f,l,k. These statements concern g-leaf omissions, not the pure R omissions treated in the preceding proof; they follow directly by exchanging the two sides of a decoupled plane and reusing the same determinant argument.

## 2. A single actual cycle contains all k sites

At this g omission, the common diagonal and ones-resolvent alignment and the exact decoupled resolvent formula yield a discrepancy row equal to the nonzero scalar rational function g_v/p_k(Z) times k. For any actual cycle of U, sum the paired rational second-coordinate differences over that cycle, retaining unchanged participants. It follows that the signed restriction of k to that cycle belongs to K. This is the exact signed-cycle principle of the [mixed-singleton decoupled proof](RANK-FOUR-F4-MIXED-SINGLETON-DECOUPLED-CLOSURE.md), section 2; it needs only a scalar row and the exact walk-response identity.

The restriction is supported only on the R shore, hence equals a multiple alpha l+beta k. The nonempty pure k type forces beta in {0,1}: on any pure k site it is either k or zero. At the two nonempty mixed types its coefficients relative to k are beta+alpha and beta-alpha, each also in {0,1}. If beta=0 both nonnegative force alpha=0; if beta=1 both at most one force alpha=0. It follows that any cycle meeting supp k contains all of supp k, irrespective of whether there are repeated rows or unchanged extra participants. This reasoning applies to both 6e and 5f, including the absence of pure l in 5f.

The one actual cycle containing k has length at least K0. A length ell contributes 2 floor((ell-1)/2) to the skew rank of a real permutation. Since the total rank is at most six, an individual cycle has length at most eight. Thus K0<=8.

## 3. The rank-six budget excludes an eight-site support and all long motions of a six-site support

Suppose K0>=6. Its even size means six or eight. If the skew rank of U is six and the k-containing cycle has length seven or eight, that cycle accounts for the entire skew rank. By section 1, N contains both k and f. The nonzero k sites already occupy at least six positions, and f has four disjoint sites, so they cannot all lie on a cycle of length at most eight. Contradiction. In particular K0=8 is impossible.

The remaining possibility at skew rank six is K0=6 and an exact six-cycle on supp k with one additional three- or four-cycle. Saturation in section 1 puts k in N. On an even permutation cycle of length six, the skew range is orthogonal to both the constant and alternating vectors on that cycle. Hence k must sum to zero separately on its even and odd positions. All six entries of k on this cycle are ±1 and each parity class has three entries. Neither signed sum can be zero. Contradiction.

A k support of size six therefore requires skew rank exactly four (the single six-cycle contributes four and the rank is even). It must be the only non-involutory cycle, precisely on supp k. We exclude this by an elementary reflection lemma.

## 4. Analytic six-cycle reflection lemma

Let C be a six-cycle permutation on six sites, and let x be a balanced sign vector with all six entries ±1. Let q_x=I-2xx^T/||x||². Then

    rank(q_x C-C^T q_x)=4.

Proof: the constant vector is fixed by both q_x and C. Work on its five-dimensional orthogonal complement. The alternating sign vector z is a left and right eigenvector of C at -1. The inner product z^T x is nonzero, since otherwise x^T ones=0 and x^T z=0 would force the two parity-class sums of three ±1 entries to vanish.

If q_x C y=-y in the five-dimensional complement, then

    (C+I)y=2 x(x^T y)/||x||².

Pair with z to conclude x^T y=0, hence y lies in the -1 eigenspace of C, the span of z. The same nonzero inner product then gives y=0. Thus q_x C has no -1 eigenvector in this complement. On it C-I is invertible, and q_x C differs from C by a rank-one matrix, so the +1 eigenspace of q_x C has dimension at most one. A real orthogonal matrix in odd dimension has a real eigenvalue, and its nonreal eigenvalues occur in conjugate pairs. Therefore exactly one dimension is at +1 and the other four consist of two nonreal conjugate pairs. Those and only those contribute to the skew rank. On the original constant line the skew rank is zero. This proves the lemma, with no numerical enumeration.

## 5. The remaining rank-four six-cycle is impossible

Return to the g omission with K0=6 and skew rank U=4. The only non-involutory cycle is C on supp k. The conjugator q_2 negates f and k and is a block diagonal orthogonal matrix with respect to this cycle and its complement, since f is disjoint from k. The residual B_2=q_2 U acts on that cycle as q_k C. By the six-cycle lemma, its skew rank there is already four, so the total skew rank of B_2 is at least four. The determinant complement bound from section 1 now forces the skew rank of B_1 to be zero.

The skew expansion with q_1 then has equality rank four, so its skew range N contains the negated plane span(l,k), in particular k. But for this exact six-cycle, the parity-class contradiction of section 3 applies again. This rules out K0=6 also at skew rank four.

We have proved K0<=4. The same argument at any pure f-leaf omission (using conjugators Q_l Q_k and Q_l Q_g, invisible unseen plane g,k, and the full scalar row on l) gives L0<=4. For completeness, the signed restriction of l is forced to be a multiple of l by the nonempty pure k row type, where l vanishes, and therefore a nonempty cycle containing an l site contains the whole l support. In both orientations the hypotheses used in the rank-six and rank-four cases are identical.

Together with the earlier lower bounds, every unresolved decoupled double-four case must have

    L0=K0=4.

## 6. Exact consequences for 5f and 6e

In 5f, the pure l type is absent and the two mixed types comprise the entire l support. The k support comprises those same mixed sites plus a nonempty pure k type, so K0>L0. This is incompatible with L0=K0=4. Consequently no decoupled double-four branch survives. All nonzero-coupling, high-mixed and scalar branches were previously closed; together those results and this argument exclude **the entire double-four 5f core**, without a bound on the exterior or graph order. The (2,4)/(4,2) unequal-leaf cases remain under study.

In 6e the two mixed sizes are equal by the mixed-moment decoupling theorem. Let M denote their combined cardinality and P_l,P_k the pure type sizes. Then L0=P_l+M, K0=P_k+M, with both P positive and M positive even. L0=K0=4 forces M=2, P_l=P_k=2. There is one site per mixed type. More explicitly, up to exchanging the leaf/shore labels, sign convention and order of the six R sites, the signed columns can be written

    l=(1,1,-1,-1,0,0),
    k=(1,-1,0,0,1,-1),

in order mixed plus, mixed minus, two pure l, two pure k. Indeed at the two mixed sites either l signs agree (then k signs oppose) or k signs agree (then l signs oppose); exchange labels if necessary. Balance then forces both pure l signs opposite the common mixed l sign and the pure k signs opposite each other. This is a six-site structural collar, not a fixed graph-order case: all exterior vertices and attachments remain arbitrary. Its decoupled pencils are (Z-a)(Z-alpha)-4 and (Z-c)(Z-delta)-4 and are coprime. Reconstruction of this remaining collar is not established here.

## 7. Audit and source limits

The two conjugators are full regular orthogonal conjugacies and both fix the actual g omission; their determinant comparison is only on card-invisible blocks at the two unseen original simple roots (coprimality proved previously). The cycle restrictions use the signed actual-cycle sums, with the pure k and both mixed row evaluations checked, rather than an arbitrary reassignment of changed sites. At rank six saturation forces the whole original f,k supports into the skew range, not just an upper bound on graph sizes. The six-cycle lemma explicitly rules out the -1 eigenvalue of q_x C on the nonconstant space using the odd parity counts, then counts the remaining orthogonal eigenvalues. At rank four q_2 really does preserve the exact six-site support because f is disjoint, so its cycle reflection lemma is a block of the actual residual. All exclusions concern structural multiplicities in an otherwise arbitrary finite graph.

Underlying [Stanić signed rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas previous low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained proof unavailable), [Mudassir Shabbir's August 2026 Godsil–McKay deck work](https://amessbee.github.io/reconstruct/) (author summary accessible, full source unavailable), and previously cited spectral/ordinary-deck alignment are credited. Renewed primary review included [Wang–Wen–Guo arXiv:2408.02488](https://arxiv.org/abs/2408.02488) and [Lv–Wang–Wang–Zhang spectral reconstruction](https://doi.org/10.1016/j.laa.2025.09.020); neither accessible statement is the uniform signed-core exclusion here. [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) indexed all-distinct proposal could overlap distinct-response instances, but no full proof accessible or validation/priority conclusion. No exact earlier opposite-shore bound identified in bounded review. No independent review or formal verification claimed. Retain on research pending review; the general conjecture remains open.
