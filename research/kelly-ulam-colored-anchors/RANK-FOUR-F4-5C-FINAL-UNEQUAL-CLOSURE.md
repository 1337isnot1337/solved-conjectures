# Final closure of the unequal 5c signed discrepancy core

31 December 2026. Restricted ordinary-deck result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The last 64 necessary midpoint tuples for the nonscalar unequal-leaf F4:01346 (5c) discrepancy are impossible. Together with the earlier scalar, equal-leaf and high-pure exclusions, **all 5c is closed**, uniformly in the order of the parent graphs and their unchanged exterior. This completes the eight proper five-type classes; the eleven six-type, six seven-type, and larger connected cores were already treated. Four-type connected/disconnected cores and rank-two discrepancies at walk corank four are not covered. This is self-audited research, not independent review or a general reconstruction theorem.

## 1. Geometry and necessary skew matrices

Use [the active-four bound](RANK-FOUR-F4-5C-ACTIVE-FOUR-BOUND.md), [the paired-count and exterior-moment reduction](RANK-FOUR-F4-5C-DOUBLE-FOUR-CLOSURE-AND-UNEQUAL-MOMENTS.md) and [the high-pure closure](RANK-FOUR-F4-5C-PURE-HIGH-CLOSURE.md). Write x,y for the four- and two-site signed leaves and t,u for the active and inactive R directions. The latter satisfy

    t^T t=4, t^T u=-2, u^T u=k in {4,6}.
    epsilon in {±1}, s=t+epsilon*y, ||s||²=6.
    K_ext=span(y,t,u)=span(s) orthogonal direct sum W.

In the original f,k,r,g ordering the coefficient tuples and R site evaluations are exactly those returned by [the earlier certificate](fivec-paired-column-count-filter.js); for m=4 use t=r, u=g, otherwise t=g, u=r. The realigned pair has discrepancy x odot s and resolvent difference (x odot s)/p(Z) where p(Z)=(Z-a)(Z-alpha)-6 is the active plane polynomial. The literal tiny y transposition was used in that realignment and fixes any x omission. At such an omission let P denote any actual matching permutation from old to realigned new card. By the signed-cycle restriction, every t site is in one actual cycle and both y sites are in one actual cycle (possibly the same one). Indeed at an inactive pure type a restriction of s has no u coefficient, then any nonzero t coefficient must be one; at the y pair it must be a multiple of y.

The two rational conjugating reflections fixing the omitted vertex are Q1=Q_s and Q2=Q_Kext. They give residuals B_i=Q_i P commuting with the old card adjacency and fixing its walk space. As proved in [the active-line theorem](RANK-FOUR-F4-UNEQUAL-ACTIVE-R-SUPPORT.md),

    rank(skew B1)+rank(skew B2)<=4,
    rank(skew P)<=2+rank(skew B1)<=6.

The two W eigenvectors are distinct (the original L projection is injective on each invisible eigenspace), and the only possible rotation blocks of either residual correspond to unseen simple W roots. Each such block has dimension at most two, contains the original W eigenvector, and the other residual is symmetric on it by the complementary determinant argument. A W root shared with the active plane contributes no skew. Consequently each W eigenvector is an eigenvector of (B_i-B_i^T)^2, including eigenvalue zero when there is no rotation. This proves BOTH necessary conditions: the square preserves W, and its restriction to W commutes with the old adjacency restriction. No assumption that the W roots are irrational or that the full invisible spectrum is simple is needed.

On actual local coordinates the integer-scaled reflections are

    3 Q1 = 3 I - s s^T,
    D Q2 = D I - D y y^T - 2 (k t t^T + 2(t u^T+u t^T) + 4 u u^T),
    D=4k-4.

Take W basis w1=2y-epsilon*t, w2=3u+s. Both are perpendicular to s and independent. Their old card adjacency images equal their original full adjacency images, because they vanish at the omitted x coordinate; W is invariant. In the y,t,u basis the actions are the corresponding submatrix of the earlier coefficient matrix, obtained by removing the x row and column. This is sufficient for exact integer compression checks, even if P moves an arbitrary outside vertex.

## 2. Exhaustive local motion certificate

The companion [fivec-large-omission-closure.js](fivec-large-omission-closure.js) starts from the 104 outputs of the earlier certificate and applies the proven pure-low and active-four filters, giving 64. It enumerates the local permutations at an x omission as follows.

* The unique t-containing cycle has length 4 through 8. Its skew rank contribution is length minus one for odd length and minus two for even length. Total rank is 2, 4 or 6.
* Additional cycles of length at least three that meet signed support are enumerated with remaining skew-rank budget, selecting any signed subset and introducing fresh distinct passive labels for other positions. Anchor the t cycle at its first t site, anchor additional cycles at their first signed site, and order these additional cycles by that anchor. This lists every relevant cycle up to permutation of passive labels. Both y sites must be together.
* Any signed site not in these cycles is fixed, paired with another remaining signed site, or paired with a distinct fresh passive label. The two y sites if outside these cycles must be paired together. Purely passive involutions may be dropped. Purely passive longer cycles likewise give independent residual skew blocks with both reflections identity there; dropping them cannot increase either residual rank and leaves all W-vector tests unchanged. At rank six for the actual permutation B2 is symmetric and saturation puts K_ext in the skew range of P. There cannot then be a purely passive longer cycle, and all signed sites are on long cycles. Cycle sums, and separate parity sums on even cycles, vanish for all y,t,u. These are used only on rank-six candidates. If the retained rank is four and B2 is nonsymmetric, the inequality forces B1 skew rank two, saturation puts s in the skew range, and the corresponding sums and support containment also hold. If an omitted passive longer cycle had raised actual rank to six, B2 could not be nonsymmetric. Thus pruning remains valid on the retained local motion.
* There are at most twelve passive labels needed. At rank six all signed sites are in cycles of total length at most twelve; at rank four the cycle union has at most eight sites, at least four of them signed, and at most six remaining signed sites can require dummy partners. Rank two is smaller. The bound is on retained permutation support, not on graph order.

For each motion compute the two scaled residual skew ranks. Reduction modulo 101 gives rigorous LOWER bounds on rational rank; rejecting when their sum exceeds four cannot erase a genuine candidate. Symmetry tests are exact integer equality. The square W-invariance test is exact by the two-vector Gram adjugate: multiply the vector by the Gram determinant and compare it to its projected numerator, with no division. The restriction-commutation test is the identity

    <A w1, K_i² w2> = <w1, K_i² A w2>,

where K_i is the scaled skew. The additional residual compression test is

    <A w1, (scaled B_i) w2> = <w1, (scaled B_i) A w2>.

Both follow from B_i commuting with the actual card adjacency. These are necessary tests, not a claim to reconstruct the full card from them.

The direct exact run leaves 48 tuples after the square and residual compression tests, all with six R sites. Every retained motion for these tuples has an exact six-cycle on R (verified in code, not assumed); its other cycles are disjoint. For every such motion the induced R graph is identical in old and realigned new parents. It must be invariant under the R permutation. Enumerate its unordered edge orbits (15 possible edges on six R sites) and require the same earlier midpoint coefficient actions. This leaves 32 tuples: in balanced six-site R, 24; in the S=2 profile, eight. The two eight-site profiles have no motion at the preceding square-test stage.

## 3. Simultaneously matching the six omitted columns

We now use the actual permutations on R, rather than just the rational residuals. Write a column on R as a binary word. For the original pair, the new column of an x leaf of sign sigma is c+sigma*t, and that of a y leaf is c+sigma*u. The realignment by the literal tiny pair restores the original R column of each y site, without changing x columns or R adjacency. Thus at an x omission the realigned pair changes only the x columns on R; at a y omission use the original pair, changing both leaf types. These are valid binary words by the construction of the original discrepancy. All exterior columns have both signed dot products zero and are unchanged in either pair.

The old cross-column configurations are the exact ordered leaf-column possibilities of the previous certificate: visible active entries are forced by the signed discrepancy; choices in an inactive block satisfy half signed-neighbor sum in each column and zero signed leaf dot product in each row. No restriction is placed on the number of exterior vertices or their adjacency elsewhere. For any omitted column, let n_old(v) and n_new(v) count remaining core columns. Let e(v) be the common unknown nonnegative integer exterior count, zero unless v is signed-orthogonal. If P maps an old column v to binary word P v, the ordinary card isomorphism requires

    n_old(v)+e(v)=n_new(P v)+e(P v).

This is true because the actual permutation preserves R and hence permutes all remaining outside columns, regardless of whether it interchanges different outside types. For each candidate motion this is a finite set of potential differences e(v)-e(P v)=n_new(P v)-n_old(v). Treat all nonexterior words as one anchored variable of value zero. A directed constraint graph assigns differences along edges; a cycle with nonzero sum is impossible, and values in the anchored component must be nonnegative. Every other component admits a sufficiently large integer offset. This gives exact feasibility for these necessary multiset constraints without bounding exterior size.

In the first pass choose an allowable x motion for each of the four x omissions, with the same old cross columns and common e. Only 16 tuples survive, all with W quadratic Z²+Z-3.

In the final pass require the same *induced R graph* at every omission. At each y omission the original full-R response qualifies for the already-proved exact quarter-turn motion characterization, with symmetric Q_R residual, using the previous certificate's R table. The induced R adjacency must commute with that actual motion too. For each of all six leaf omissions impose the above multiset equations and the exact ordered degree-class condition of the previous certificate. In particular, if old omitted column is c, new omitted column is c+delta and old and new full degrees at corresponding R sites agree, then

    d(P i)-d(i)=(c+delta)(P i)-c(i).

This fixes degrees up to a constant on each cycle; order/equality patterns are represented by the earlier finite relative-shift range. Every full degree class has zero signed sum on both R directions, by the earlier proved degree-class balance. The same ordered degree pattern must hold for every omission. Use one common exterior count vector e and one common degree pattern for all six, with possibly different actual motions. This is still only a necessary condition; no claim that this data suffices for card isomorphism.

Direct exact output:

    input                          64
    afterSquare                    48
    afterRGraph                    32
    afterLargeColumns              16
    afterBothColumnsAndDegree       0
    finalNonemptyIndividualOptions 80

The last figure counts local graph/cross-column configurations admitting individually feasible deletion options before enforcing their joint consistency; none passes the joint test. All arithmetic is bounded integer arithmetic, except the deliberately conservative finite-field rank lower bounds. The code uses the previous certificate as a dependency and checks these stage counts. Its pinned commit is [bb028266df397774e83771df76b91111fdfd793d](https://github.com/1337isnot1337/solved-conjectures/blob/bb028266df397774e83771df76b91111fdfd793d/research/kelly-ulam-colored-anchors/fivec-large-omission-closure.js), blob 8d2b37cc93536fc21d2c33deda2aa421d13319f3. A redundant direct replay with the rank-four saturation pruning removed gave the same stage counts and final zero.

## 4. Audit, attribution and scope

The reflection scale uses Gram determinant 4k-4, not the orthogonal R formula from 6e. The W basis corrects the nonzero t/u overlap. The residual square condition uses the at-most-two-dimensional unseen-root card spaces, including possible visible doubled roots rather than assuming simple spectrum. Passive-label truncation retains any signed-to-passive transposition and does not bound the number of exterior columns. The rank-six parity filter is evaluated on the actual ordered cycle, not its unordered selection. The exact six-cycle on R is a certified output of the necessary tests, not an input for the larger-leaf omission. The last compatibility search uses the same graph and same old cross columns for both leaf types, including the original-vs-realigned column change, and a common exterior count and degree pattern. It is an exclusion of a structural class for arbitrary parent order, not a numeric-order test or proof of all of Kelly–Ulam.

Credit [Stanić's signed classification](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), [ProofAtlas earlier low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (retained full argument unavailable), and [Rutz](https://aixiv.online/abs/2612.12018) (distinct walk-response claim, abstract only accessible; no conclusion about correctness). No exact earlier structural exclusion located in bounded search; no priority guarantee. Written self-audit and direct exact certificate only; no independent review or formal verification. Retain with the consolidated open campaign on research.
