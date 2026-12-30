# Scalar 6f: two four-site signed supports and opposite matching flags

30 December 2026. Restricted ordinary-deck structural refinement for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). In the scalar branch of the proper six-type discrepancy 6f at common walk corank four and discrepancy rank four, the two disjoint signed supports of f and g each have cardinality two or four. Both two reconstruct by a literal permutation. If both four occur, the two induced graphs on the signed supports are each invariant under a four-cycle; exactly one contains the opposite-pair matching of that cycle. This is a size bound on the forced signed supports, not a total graph-order bound. The remaining scalar cases and the exceptional nonscalar branch remain open. Self-audited, no independent review or priority claim.

## 1. Setup and the actual cycle-sum restriction

Use the scalar branch of the [6f pencil dichotomy](RANK-FOUR-SIX-TYPE-F4-6F-PENCIL-DICHOTOMY.md). The six signed row types are g,k,h-k,h+g,f,f+k, with unsigned positive sizes a,b,m,n,e,j. In the scalar case a e=n j. Let L=span(f,g), R=K intersect L-perpendicular, h_0=h-c_0 g and k_0=k-d_0 f, where c_0=n/(a+n), d_0=j/(e+j). Then c_0+d_0=1, D=f odot h_0+k_0 odot g crosses L and R with invertible cross block, and F preserves the orthogonal splitting. Negating L and fixing R and K-perpendicular conjugates the full parents. The supports of f,g are disjoint, of even cardinalities e+j and a+n, by perpendicularity to ones. However, R is not assumed to have disjoint coordinate support from L.

Choose an actual omitted vertex v of the h-k type. It is outside both supports of f,g and its projected vector onto K lies in R, nonzero. Because the cross block of A on L/R is -D/2 and invertible, that projection cannot be an eigenvector by itself. The common scalar quadratic has exactly two roots, each of multiplicity two, so both roots are visible at v. The regular rank-two conjugator Q_L fixes v. For an actual matched ordinary-card permutation U=q B on survivors, where q=Q_L restricted to the card, the residual B commutes with the old card and fixes its walk space. The earlier apex zero-extension multiplicity bound (used in [the 6g nonfull closure](RANK-FOUR-SIX-TYPE-F4-CANONICAL-TWO-CARD-CLOSURE.md) and [F4 leaf support reduction](RANK-FOUR-F4-LEAF-PAIR-SUPPORT-BOUND.md)) implies that all invisible card eigenspaces have dimension at most one, since both doubled full roots are visible at v. Consequently B is symmetric, and the exact rank expansion of U-U^T gives skew rank at most four.

Here the full rational discrepancy column at v is a nonzero scalar multiple of f-g, with the harmless overall sign of v. The signed-cycle restriction from the preceding scalar support arguments applies to each actual card cycle: on that cycle the coordinate restriction of the signed vector f-g belongs to K. The reason is that the two paired card-point coordinate differences sum to zero around an actual matching cycle; after dividing out their common nonzero rational factor the walk-response equality says precisely that the restricted signed vector annihilates every full walk coordinate. This applies whether or not any of the paired points repeat.

The restricted vector is supported on supp(f) union supp(g), hence vanishes at all pure k and h-k sites. Within K, vanishing at those independent row types forces both h and k coefficients zero. Thus it belongs to L, and because the supports of f,g are disjoint with nonzero entries throughout, every cycle that meets one support contains that entire support. It may contain both, or extra unchanged sites. This is the key statement despite the coordinate overlap of R with L.

## 2. Each signed support has size at most four in the scalar case

Suppose both supports have at least four sites. They cannot be in a common cycle: it would have length at least eight and skew rank at least six, exceeding four. Separate cycles each have length at least four, and each contributes skew rank at least two. Hence the skew rank is exactly four and both cycles have exactly four vertices: length five or more contributes rank at least four on its own. Both supports have size four, each is precisely one of the two cycles, and every other survivor motion is involutory.

If one support, say supp(g), has size two, Q_g is a literal transposition on the full graph because the two nonzero signs of g are opposite. If both supports have size two, Q_L=Q_f Q_g is already a literal permutation and reconstructs.

Otherwise replace the new parent by A''=Q_g A' Q_g=Q_f A Q_f. This is just a relabeling of the new parent. At the unchanged omitted h-k vertex v, Q_g also preserves the omission, so the old/new cards still have an actual permutation conjugacy after this relabeling. The new full pair preserves the common K and M=K-perpendicular, since Q_g does so. Both restrictions on K satisfy the same quadratic identity, and therefore their resolvent difference is (A''-A)/p, by the explicit formula for the inverse on a two-root invariant spectrum. At v the changed column is a sign multiple of f alone: the old projection of e_v lies in R, and the cross action of A is -D/2, so reflecting only f reverses exactly the f contribution of D e_v. Both doubled original roots remain visible at v, as before. The regular conjugator is now Q_f of rank one away from identity, its residual is symmetric, and the actual relabeled card permutation has skew rank at most two. The signed-cycle restriction on its changed line forces all of supp(f) into one actual cycle: a vector in K supported on supp(f) vanishes at pure k and h-k and at every g-support site, hence belongs to span(f). With at least four sites it must be an exact four-cycle. Thus the other support has size four.

All of this uses only the fixed h-k omission, not an unproved matching after relabeling at a site moved by the tiny transposition. The possible nontrivial support sizes are (2,4), (4,2), or (4,4). In particular every one of the four types g,h+g,f,f+k has individually bounded size, while the other two type sizes and the exterior remain potentially unbounded.

## 3. Both-four case: the two induced graphs have different matching flags

Assume both supports have size four, so a+n=e+j=4 and a e=n j. Substitution gives a=j and n=e. Put tau=a e/4=n a/4. The earlier Gram relations now give

    ||h_0||²=m+tau,
    ||k_0||²=b+m+tau,
    h_0·k_0=-m.

At the h-k omission the actual non-involutory permutation consists exactly of the two four-cycles on supp(f), supp(g). In the skew rank expansion with the symmetric residual, equality of ranks four implies that the skew range N contains L. Since the two cycles are disjoint and each has a quarter-turn plane as its skew range, f belongs to the quarter-turn plane of its own cycle and g to that of the other.

Each of the two induced ordinary graphs on these supports is unchanged between the full parents: the signed discrepancy has no within-support entries, as is also immediate from the six-type row matrix. The actual four-cycle on a support preserves that induced graph. Any simple graph on four coordinates invariant under a cyclic permutation of length four is a union of the orbit of four adjacent cycle edges and the orbit of two opposite-pair edges. Its adjacency on the quarter-turn plane acts as -beta I, with beta in {0,1} recording whether it includes the opposite-pair matching. Indeed the adjacent cycle adjacency is U_C+U_C^T, zero in that plane, and the matching is U_C²=-I there. Denote the two matching flags by beta_f,beta_g.

Use the orthonormal basis (f/2,g/2) of L. The symmetric midpoint restriction F_L has diagonal p_f=-beta_f, p_g=-beta_g by the preceding local graph calculation, and let its off-diagonal be x. The restriction of D² in this same basis is

    D²|L=4 [ m+tau   -m ;
             -m       b+m+tau ].

This follows by applying the cross dyads f odot h_0+k_0 odot g twice, using ||f||²=||g||²=4. Since the scalar anticommutation identity implies F_0 commutes with D², and F has no L/R cross term, commuting the two displayed L matrices gives

    b x=m(p_f-p_g).

Next put mu=(theta+eta)/2 for the two common scalar invisible roots. The off-diagonal of

    (F_L-mu I)²+D²|L/4=(theta-eta)² I/4

is exactly x(p_f+p_g-2mu)-m=0. Since m>0, x is nonzero. Since b>0, the commuting equation gives p_f!=p_g. Therefore {p_f,p_g}={0,-1}: exactly one of the two local regular four-site graphs includes the opposite-pair matching of its actual cycle, and the other does not.

More precisely, with epsilon=p_f-p_g in {+1,-1},

    x=epsilon m/b,        theta+eta=-1-epsilon b.

This is a necessary spectral relation involving the pure k type size b. It does not yet impose an upper bound on b or exclude the both-four configuration.

## 4. Scope and audit

The cycle-sum argument is applied at a type outside f and g supports, so im(q-I)=L or span(f) is valid on the survivor card. Both scalar full roots have visible projected omitted directions by invertible cross coupling, despite the overlap of the R-plane's coordinate support with L. No repeated-response assumption is needed, because the signed restriction is taken on each actual matching cycle rather than demanding pointwise distinctness. The tiny transposition case only relabels the new parent and uses the same fixed omitted site. In the both-four case saturation forces the signed support vector into the quarter-turn plane before evaluating the induced graph matching flag. The Gram computation uses the scalar equality a e=n j, and the off-diagonal scalar identity rules out equal matching flags; no scalar-D² assertion is made.

The scalar 6f branch is still open with the stated signed-support bounds; its three-root nonscalar exceptional branch is untouched. General Kelly–Ulam, full corank four, and the other open proper signed cores remain unresolved. Credit [Stanić's rank-four classification](https://doi.org/10.26493/1855-3974.3666.43a), [ProofAtlas earlier low-corank work](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) (full retained argument unavailable), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), and [Shabbir switching note](https://amessbee.github.io/reconstruct/). [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) potentially overlaps any distinct-response cases, full manuscript unavailable, no validity or priority conclusion. No exact prior 6f support/matching flag argument found in bounded review. Self-audited, no independent or formal verification; retain on research.