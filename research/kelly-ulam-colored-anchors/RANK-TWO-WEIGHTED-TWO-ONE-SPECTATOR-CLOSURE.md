# Coupled rank-two cyclic split (2,1) with one spectator: repeated responses included

31 December 2026. Restricted theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For ordinary hypomorphic simple graph adjacencies A,A' aligned by matching actual cards, assume the common walk-invisible space has dimension four and their nonzero rank-two discrepancy has disjoint cyclic pieces of dimensions (2,1) plus an invariant one-dimensional spectator. Then the graphs are isomorphic, even with repeated full walk responses and coincident eigenvalues.

This completes the remaining **actually aligned rank-two** branch at walk corank four together with the [invariant case](RANK-TWO-WEIGHTED-INVARIANT-REPEATED-CLOSURE.md), [full (2,2)](RANK-TWO-WEIGHTED-BALANCE-AND-TWO-TWO-CLOSURE.md), and [full (3,1)](RANK-TWO-WEIGHTED-THREE-ONE-REPEATED-CLOSURE.md). It does not silently transfer actual card alignment to a relabeled pair or assert the corank-four reconstruction theorem outright.

Credit the positive-exponent weighted-count lemma of [Leandre Rutz's 28 December pinned manuscript](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), Section 2, as directly read and checked previously. Its full distinct-row theorem awaits independent review; no new priority claim in its scope.

## 1. Reduce the class-balanced factor to the coupled side

Use x, K, D and the rank-two discrepancy Delta=pq^T+qp^T as before, with x a common full ones walk function recovered from the deck and D the span of repeated-response pair differences. The [cyclic split](RANK-TWO-CYCLIC-SPLIT.md) yields disjoint coordinate pieces Lp of dimension two and Lq=span(q), with K=Lp direct sum Lq direct sum W where W is the invariant spectator line. Let X=supp(p), X_*=support(Lp), and Y=supp(q); X_* and Y disjoint. Cross coupling from Lp to Lq is −q p^T/2, and reflecting either piece conjugates A to A'.

The weighted edge obstruction gives p in D or q in D. If q in D, partition its signs into disjoint opposite-sign pairs within each response class. The pair differences lie in K and are orthogonal to Lp because their support is Y. Their span E_q therefore lies in Lq direct sum W, dimension two. If there is one pair, reflection on q is a literal transposition. If there are two, E_q=Lq direct sum W; its reflector is the literal pair transposition product and is Q_q Q_W, with Q_W commuting with A. Either gives isomorphism. Thus for nonisomorphic candidates q not in D and p in D.

Partition p into m disjoint opposite-sign pairs within its repeated-response classes; each pair difference has norm squared two. Their span E in K is orthogonal to q, so m<=3. If m=3, E=Lp direct sum W by dimension. Its reflector is Q_Lp Q_W, which conjugates A to A' since the spectator reflection commutes with A. It is literal. Thus m is one or two.

## 2. A single duplicate pair on the coupled side

If m=1, p is the difference on a two-site duplicate pair, with common x_p. Let r be a nonzero vector spanning the perpendicular line in Lp. By internal cyclicity and the cross coupling,

    A p=a_p p+c r−q,  A r=a_r r+c_r p,

where both c,c_r are nonzero. Transposing the p pair in A' gives a binary zero-diagonal adjacency A'' which is Q_r A Q_r (the p transposition times Q_Lp is Q_r). As in the full (2,2) proof,

    A''−A=−2c_r(p r^T+r p^T)/||r||².

The zero diagonal gives r=0 on the two p sites, and the nonzero ternary cross entries give uniform magnitude of its nonzero coordinates. Scale r to a balanced signed indicator, retaining nonzero couplings.

If r in D, its opposite-sign pairing supplies one or two independent directions supported on r and orthogonal to p and q. They belong to span(r) direct sum W by orthogonality and dimension. If one, Q_r is literal; if two, their literal reflector is Q_r Q_W, conjugating A to A''. Since A'' is isomorphic to A', either proves the desired conclusion. Thus r not in D.

Now the weighted star of center exponent one and leaves a,b, on the original matched pair, gives

    0=c x_p (Q_a R_b+Q_b R_a),
    Q_a=q^T x^a, R_a=r^T x^a,

by the identical cancellation calculation in [the full (2,2) proof](RANK-TWO-WEIGHTED-BALANCE-AND-TWO-TWO-CLOSURE.md): Delta x^a=p Q_a and p^T A x^a=c R_a−Q_a. Both q,r are not in D and supported disjointly outside the p pair. First nonzero moments a,b satisfy a<=|Y|−1, b<=|supp(r)|−1, so a+b+1<n. The symmetric two-term product cannot cancel by minimality, contradiction. This treats m=1, without needing to understand the coordinate support of the spectator.

## 3. Two duplicate pairs force the spectator onto that shore

If m=2, let the pair differences be p_1,p_2 and take p=p_1+p_2, w_0=p_1−p_2. Then E=span(p,w_0). If E=Lp its reflector is literal and hence gives an isomorphism. Otherwise w_0 has nonzero projection on W: it is orthogonal to p,q, so lies in the plane (Lp intersect p-perp) direct sum W, and if its W component vanished it would belong to Lp. A nonzero spanning vector of W is therefore a linear combination of w_0 and a vector of Lp perpendicular to p. Both are supported on X_* (w_0 is supported on X). Consequently W is supported on X_* as well.

Put V=Lp direct sum W, dimension three. We have K=V direct sum span(q) with disjoint supports X_*,Y. Every repeated pair is within one shore and its difference lies in that shore's subspace, by the same balanced coordinate restriction argument as the full (3,1) proof. Let D_X=D intersect V, the sum of all class-difference spaces in X_*; 2<=d=dim D_X<=3 because E subset D_X.

The induced adjacency H=A[X_*] preserves V, and the cross action from V to Y is −q p^T/2: the original Lp has that cross action, while W is invariant and orthogonal to p. For each active response class C of p, projection of A e_y for y in Y onto D_C is −q_y p_C/2. Since p_C has both signs, the binary entries force its class mean to be 1/2 and p to be nonzero at every site of C. Thus all its active classes are even and fully signed. Since p has four nonzero sites, either one class of size four or two size-two classes.

## 4. Weighted stars on the disjoint shores

For completeness the propagation argument from the [full (3,1) proof](RANK-TWO-WEIGHTED-THREE-ONE-REPEATED-CLOSURE.md) works without assuming all V cyclic. Center exponent t, put u_t=p*x^t, C_t=p^T u_t, h_t=H u_t. The p_C span ensures u_t in D_X and therefore in V as a rational vector. We have A u_t=h_t−C_t q/2. Subtract the weighted two-leaf star with weights t,a,b, using Delta x^a=p Q_a:

    0=Q_a h_t^T x^b+Q_b h_t^T x^a  (t+a+b<n).

If h_t not in the rational extension of D_X, it is balanced and supported on X_*; its first nonzero moment index b is at most |X_*|−d−1, since that shore meets exactly |X_*|−d full response classes. Since q not in D, first nonzero Q_a has a<=|Y|−1. For t<=d+1 the total is <=n−1; minimality again prevents cancellation. Thus h_t lies in the rational extension of D_X for these t. Vandermonde on the nonzero distinct active class values, using the first g center exponents (g is number of active classes, at most two), gives H p_C in D_X for each C.

If d=2, the active four signed sites must be two size-two classes: a size-four class would contribute dimension three. Their differences span E=D_X. The propagation just proved makes H preserve E, so the actual cyclic space Lp generated by p under H is contained in E. Both dimensions two, hence Lp=E and its reflector is literal. This is isomorphism.

## 5. The dimension-three class space

It remains d=3, so V=D_X. If the full nontrivial response classes in X_* have sizes 2+2+2, their three pair transpositions negate V. Since V=Lp direct sum W and W invariant, their literal permutation conjugates A to A'. If the sizes are 3+2, at most the size-two class can be active (every active class fully signed, even), whereas p has four active sites. Impossible.

If there is one class of size four, V is the entire balanced subspace on that class, and its support X_* is exactly those four sites. Indeed D_X contains only that class's differences and V=D_X, while Lp supported within it and already has p nonzero on all four. The induced binary H preserving V is regular. A four-vertex regular simple graph is empty, a matching, a four-cycle, or complete. A balanced signed vector with two plus and two minus signs is an eigenvector in each: for the matching either its two edges pair equal signs (H p=p) or both pair opposite signs (H p=−p); its complement the four-cycle acts by −I−H on balanced vectors, preserving the line. The empty and complete graphs also preserve the line. Hence p cannot generate a dimension-two cyclic piece, contradiction.

All choices of the class-balanced factor and its pairs have now been exhausted, proving this branch. Combined with the pinned proofs linked above, this excludes every nonzero rank-two difference between actually card-aligned nonisomorphic ordinary deck mates at walk corank four. Full-rank branches after a weak literal realignment require their own verification, because changed card labels need not imply equal corresponding diagonal resolvents. General reconstruction remains open.

## 6. Attribution and self-audit

Credit Rutz's earlier weighted-count lemma and the earlier [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) spectral/finite-core route. The 31 December targeted prior search also found [Farrugia](https://arxiv.org/abs/2612.33579) and [Zhu–Yue](https://arxiv.org/abs/2609.36895) treating corank-two walk-matrix inversion rather than this ordinary reconstruction repeated-response result. No verified general theorem or exact earlier repeated spectator closure identified in bounded review; priority uncertain.

Audit: in q-balanced case, E_q is orthogonal to Lp by coordinate support, even if the spectator overlaps both original shores; only dimension and spectator invariance are used. For single p pair the auxiliary transposition is a binary diagonal/cross-entry test, not a claimed new matched-card alignment. If r class-balanced, the span of its sign-pair differences truly lies in span(r) direct sum W by orthogonality to p,q. The critical two-pair reduction localizes W without assuming disjoint spectator support initially: its nonzero projection in w_0 gives a spanning spectator vector supported X_*. After this proved localization all class and moment support arguments legitimately use the two disjoint balanced pieces. The star calculation uses each graph's own full x, actual original alignment, and a strict weight bound, even for rational h_t. The final class-four regular graph claim checks all binary possibilities and the actual signed p, not merely the eigenvalue count of an arbitrary balanced vector. Direct written self-audit only; no independent review or formal verification, keep on research.
