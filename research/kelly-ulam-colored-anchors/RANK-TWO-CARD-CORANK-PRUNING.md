# Compressed card permutation cycles force large card walk corank

**28 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Extends the paired-fingerprint cycle constraints in [RANK-TWO-LINE-INTERSECTION-CYCLES.md](RANK-TWO-LINE-INTERSECTION-CYCLES.md) and the common-matching exclusion in [RANK-TWO-COMMON-MATCHING-EXCLUSION.md](RANK-TWO-COMMON-MATCHING-EXCLUSION.md). Prior ProofAtlas repeated-spectrum card permutation bounds and all-corank cyclic splitting explicitly credited. This is a self-audited partial criterion, not an independent review or a general resolution.

## 1. Setup and actual isomorphisms of cards

Use a complete persistent colored deck, with full b columns distinct within their colors, so corresponding omitted vertices in possible deck mates are aligned. Suppose A,A' differ by a nonzero rank-two adjacency difference. By the earlier projective localization, its full A-cyclic space W is contained in one projective response class C within one color, and W is contained in the constant invisible space K.

Use the earlier all-corank cyclic splitting (a prior ProofAtlas route; supporting derivation in [RANK-TWO-CYCLIC-SPLIT.md](RANK-TWO-CYCLIC-SPLIT.md)). It decomposes W into disjoint-coordinate orthogonal cyclic pieces L_p,L_q and expresses A' as the conjugate of A by the orthogonal reflection Q_q negating L_q. This reflection commutes with the colored potential D (both cyclic pieces are supported in a single color), fixes all color-indicator vectors (since W lies in K), and fixes every coordinate basis vector outside the coordinate support of L_q.

The full resolvent difference T=E'-E has rank two, with a single cross block of rank one between L_p,L_q and its transpose. Choose rational factors T=fg^T+gf^T with f in L_p and g in L_q over the field, having disjoint nonempty supports X,Y. These supports can be strictly smaller than the full coordinate supports of the pieces, but X is wholly disjoint from every coordinate of L_q. If range(A'-A) itself is invariant, the two pieces are lines spanned by constant signed p and q and f,g can be taken as scalar multiples of p,q.

For any v in X, the reflection Q_q fixes e_v and therefore restricts to the survivor coordinate space, with an orthogonal reflection Q_0 of the same rank r_q=dim L_q of its difference from identity. It conjugates the respective card adjacency matrices A_0,A'_0. The actual complete colored deck equality supplies a color-preserving permutation P of the survivors with P A_0 P^T=A'_0. Here P is a genuine card isomorphism, not an invented multiset matching.

## 2. Upper bound on its permutation rank

Let R=Q_0 P. Since Q_0 is an involution, R A_0 R^T=A_0. Both factors preserve the survivor color indicators and commute with the survivor diagonal potentials D_0. Therefore R commutes with both A_0 and D_0, is orthogonal, and fixes the observation matrix V_0's row vectors.

Let K_0 denote the card's constant-coordinate invisible space for its complete colored response B_0=V_0(D_0-A_0)^(-1). It is directly measurable from the card, without a full graph completion. The commutation yields B_0 R=B_0 as a rational identity. Taking all polynomial coefficient rows after a common denominator is cleared shows that R fixes the constant row span (transpose using orthogonality), which is K_0-perpendicular. This does not require K_0 itself to be color-invariant. Thus rank(R-I)<=dim K_0.

Since P=Q_0 R, the usual rank subadditivity gives

```math
\operatorname{rank}(P-I)\le r_q+\dim K_0.
```

The same inequality holds with the ordinary univariate walk corank of the card in place of dim K_0, even if only the all-ones observation is used: the two factors fix ones, and R commutes with A_0, so it fixes the span of all A_0^k ones. The colored version is at least as strong.

## 3. Lower bound that allows arbitrary migrations of unchanged sites

For the chosen omitted v in X, the aligned local paired fingerprints of all survivors outside Y are identical in the two candidates, since their corresponding T_vi entries are zero. On Y each old/new pair is different, with both points lying on the same full-site line of slope 2 lambda_i/lambda_v, as established in RANK-TWO-LINE-INTERSECTION-CYCLES.

Consider any cycle of the genuine card permutation P (identify its induced bijection on vertex sites). Each old pair matches the new pair at the next site. If the next site is outside Y, its new pair equals its old pair, so continue around the cycle until reaching the next Y site. Deleting all the intervening unchanged sites in a cycle that meets Y thus gives a valid old-to-new paired-point matching cycle on Y. This operation requires **no** preservation of Y by the card isomorphism: arbitrary migration through exterior sites is permitted. If a cycle met Y just once, compression would match the changed pair to itself, impossible. If it met Y twice, compression would identify two distinct points with the unique intersection of two distinct lines, also impossible. More formally, the compressed matching is a permutation of Y that obeys precisely the one-/two-cycle exclusion and the cycle-wise balances from the line-intersection file.

Consequently each actual permutation cycle meeting Y contains at least three Y sites. For invariant signed differences it must contain at least four: the cycle-wise sum of g_i is zero, and all g_i are a common nonzero scalar times +/-1. This stronger lower bound also applies whenever L_q is one-dimensional, even if L_p has higher dimension: in that case the cyclic piece is the line spanned by the original signed factor q of the adjacency difference.

If the nontrivial cycle lengths of a permutation are ell_j, then rank(P-I)=sum_j(ell_j-1), because the fixed real vector subspace consists of vectors constant on each permutation cycle. Let m=|Y| and k be the number of actual cycles meeting Y. Their total lengths are at least m; they each contribute at least the number of Y sites they contain minus one. Hence

```math
\operatorname{rank}(P-I)\ge m-k
\ge m-\lfloor m/3\rfloor.
```

In the constant signed case replace the denominator three by four.

If in addition the constant signed factor on Y is support-minimal as a nonzero constant response relation on Y (for example dim(K intersect coordinate-Y)=1), there can be only one compressed cycle. Indeed each such cycle supplies a nonzero restriction of the signed factor whose full b-weighted sum is zero by the cycle-wise lambda balance; it is then a constant element of K. Two cycles would give disjoint smaller relations, a contradiction. In this case the rank lower bound becomes m-1. No constant-kernel inference is made from a general field-valued g restriction.

## 4. Necessary card corank and deck-visible pruning

Combine the two bounds for each omitted v in X:

```math
\dim K_0(v)\ge |Y|-\lfloor|Y|/3\rfloor-\dim L_q .
```

For a signed line L_q, improve this to

```math
\dim K_0(v)\ge |Y|-\lfloor|Y|/4\rfloor-1,
```

and to |Y|-2 if that signed support is minimal. Reverse the roles for every omitted i in Y. These inequalities also hold using the ordinary card walk corank.

In particular in the invariant rank-two case both pieces are lines, and the previous common-matching theorem requires every full degree band within each active support to have at least six sites. Thus |X|,|Y|>=6 and **every deleted vertex in either active support must have card invisible dimension at least four**. This follows since m-floor(m/4)-1>=4 for m>=6. The result applies to cards with arbitrarily many sites and allows their actual isomorphisms to move extra unchanged sites.

This gives a practical exclusion certificate: compute the set S of full vertices whose (identified) actual deleted cards have constant invisible dimension at least four. Under the distinct-b and invariant-rank-two hypotheses, any rank-two adjacency difference must have support entirely within S and within one projective response class. If every class C satisfies dim(K intersect coordinate-(S intersect C))<2, no such rank-two difference can occur. More generally if dim K<=3 and each projective class supports an invisible space of dimension at most two, any rank-two ambiguity has invariant range by localization, while rank three is excluded by the ordinary local triangle theorem. The same S-pruning test therefore yields reconstructibility under those checkable conditions. In particular a colored deck whose every card has invisible dimension at most three gives reconstruction in this low-dimensional setting. No analogous higher-rank exclusion is asserted.

The older ProofAtlas route already reported permutation-rank/spectral-multiplicity bounds in low walk corank. The specific refinement here is the compressed actual-card cycle argument from paired exact response and diagonal fingerprints, which handles arbitrary runs of unchanged sites and forces at least four changed signed sites per permutation cycle. It combines with the new six-site degree-band lower bound to raise the necessary card corank, rather than assuming that the actual card permutation acts on the switched sites alone.

## 5. Prior art and audit

[ProofAtlas graph reconstruction working record, August 2026](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) explicitly reports all-corank cyclic splitting, reflection-rank bounds and repeated-spectrum finite-core tasks; the full retained equations were unavailable, so exact overlap remains uncertain and no priority is claimed for those underlying techniques. [Wang–Wen–Guo 2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) gives previous orthogonal reconstruction criteria involving an almost-controllable card; [Godsil–McKay 1982](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf) is classical orthogonal switching. This note supplies the precise paired-response compression and resulting corank-pruning criterion, subject to the stated hypotheses. No accepted general resolution was found in the bounded current search.

Audit: reflection Q_q fixes every omitted v in X because its whole cyclic piece has disjoint coordinate support, not just because q_v=0. It preserves the color potentials and observation rows since that piece lies in one color and K. Card isomorphisms preserve their colored local paired fingerprints. The commuting R fixes their constant coefficient row span by the exact rational identity, and permutation rank is over the reals. Compressing a genuine permutation cycle through unchanged sites maintains equality of entire paired fingerprints and preserves cyclic multiplicities. A one-/two-site compressed cycle is impossible by distinct slopes and nonzero T, even if there are many unchanged sites between them. Signed cycles have even size by their independent zero-weight sum. Restricting a constant signed factor to a cycle gives a genuine constant response relation, unlike a general field-valued vector. The lower count uses only cycles meeting Y and ignores all other contributions, so it remains a lower bound if exterior migrations are extensive. The new pruning conclusion invokes invariant range only after the local dimension condition; the ordinary rank-three theorem does not need such an assumption. General high-rank, repeated full b and noninvariant rank-two remainders are unresolved; keep on research.
