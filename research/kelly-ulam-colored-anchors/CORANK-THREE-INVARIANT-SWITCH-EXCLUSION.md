# Saturated skew-rank obstruction for invariant switches at walk corank three

**28 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** This closes the invariant-rank-two branch under distinct full response columns at ordinary walk corank three. It does not close the one-sided coupled branch or the repeated-response cases in general. Self-audited; no independent review or formal verification. Keep on research. Prior ProofAtlas finite-core route and multiplicity bounds explicitly credited.

## Statement

Let two finite simple graphs on at least three vertices have identical ordinary vertex-deleted decks, with vertices aligned by matched card occurrences. Denote their adjacencies by A,A', the common full ordinary walk-invisible space by K, and its dimension by k. Assume k=3 and that the full response columns b_i=1^T(zI-A)^(-1)e_i are pairwise distinct. Then a nonzero difference Delta=A'-A of rank two **cannot have A-invariant range**.

As a consequence, under these distinct-response hypotheses every nonisomorphic ordinary deck mate at walk corank three has a rank-two difference whose full cyclic space has dimension three and splits as cyclic pieces of dimensions 2+1. This reduction uses the separately proved rank-three exclusion in [ORDINARY-RANK-THREE-EXCLUSION.md](ORDINARY-RANK-THREE-EXCLUSION.md) and the prior cyclic splitting audited in [RANK-TWO-CYCLIC-SPLIT.md](RANK-TWO-CYCLIC-SPLIT.md). It is not general corank-three reconstruction.

## 1. Minimal signed support and the multiplicity budget

Use the notation and deck extraction in [ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md), sections 1, 3 and 5, without assuming k=2. A nonzero invariant rank-two Delta has signed balanced disjoint factors p,q, with Delta=pq^T+qp^T, X=supp(p), Y=supp(q). The full invariant two-dimensional space U=span(p,q) lies in K. Its cross coefficient in the normalized p,q basis is -||p||||q||/2, nonzero, so neither p nor q is an eigenvector of A and no nonzero U-eigenvector vanishes at a site of either signed support.

The full resolvent difference is a common nonzero rational scalar times pq^T+qp^T. The paired-fingerprint compression and degree-band theorem [RANK-TWO-COMMON-MATCHING-EXCLUSION.md](RANK-TWO-COMMON-MATCHING-EXCLUSION.md) imply |X|,|Y|>=6. Each is even. Here its line-intersection arguments apply to the ordinary scalar b model (all columns are in one projective class). Since the subspaces of K supported in disjoint X,Y have total dimension at most three, and each contains its signed factor, at least one is one-dimensional. Interchange p,q if necessary so that K intersect R^Y=span(q), where R^Y denotes vectors supported in Y.

Fix v in X. The reflection Q=I-2qq^T/||q||^2 restricts to the v-deleted card, since q_v=0. It conjugates A_0 to A'_0 and fixes card ones. Take an actual card isomorphism permutation P, so P A_0 P^T=A'_0. Then R=QP is orthogonal, commutes with A_0 and fixes the card walk space pointwise.

For each invisible card eigenspace of multiplicity m_mu, the apex neighbor vector imposes at most one independent linear constraint. A subspace of dimension at least m_mu-1 of eigenvectors can therefore be extended by a zero at v to full invisible eigenvectors. Their direct sum S is A-invariant, lies in K and vanishes at v. It intersects U trivially: otherwise their common invariant subspace contains a U-eigenvector that vanishes at v. Thus sum_mu(m_mu-1)<=k-2=1 (sum over nonempty invisible eigenspaces). In particular there is at most one two-dimensional invisible card eigenspace and all the rest have dimension one.

Let skew(M)=M-M^T. On card walk space R is identity, and it preserves each invisible eigenspace. Its skew rank is at most two, with equality only when the unique doubled invisible eigenspace exists and R restricts to a nontrivial rotation there (angle neither 0 nor pi). In that event the doubled eigenspace is exactly the range of skew(R).

Since P=QR,

```math
\operatorname{skew}(P)=\operatorname{skew}(R)+(Q-I)R-R^T(Q-I).
```

The final skew summand has rank at most two because rank(Q-I)=1. Therefore rank(skew(P))<=4, i.e. P has at most two conjugate pairs of nonreal eigenvalues with multiplicities.

All actual P cycles meeting Y compress through unchanged paired fingerprints to cycles on Y of even length >=4. The signed q restriction to each compressed cycle is a nonzero constant invisible relation (the cycle-wise weighted b sum is zero). Since K intersect R^Y is one-dimensional, there is exactly one compressed cycle on all Y. If m=|Y|, the actual permutation cycle containing it contributes at least m/2-1 nonreal pairs. Since m>=6 and the upper bound is two, m=6.

## 2. Equality in the rank bound locates a full eigenvector

For each v in X, the actual permutation P has one cycle containing all six sites of Y. Its length is 6 or 7, since a length of at least 8 would contribute three nonreal pairs. It consumes the entire two-pair budget, so every other cycle has length at most two. In particular the range of skew(P) is supported on Y plus at most one site z outside Y (the possible seventh site of that cycle).

Here rank(skew(P))=4. Both terms on the right side of the skew decomposition have rank at most two. Consequently they each have rank two, and the range of their sum equals the sum of their ranges: inclusion always holds and both sides have dimension four, by rank subadditivity and equality. In particular

```math
\operatorname{range}(\operatorname{skew}(R))
\subseteq \operatorname{range}(\operatorname{skew}(P)).
```

As observed above the range on the left is the entire doubled invisible eigenspace. In its two dimensions one can choose a nonzero card eigenvector orthogonal to the apex neighbor vector. Extend it by zero at v to a vector h_v in K. This is a full A-eigenvector, supported on Y plus at most one exterior site, by the saturated rank support inclusion.

It cannot be supported entirely in Y: otherwise h_v is a nonzero multiple of q, which is not an A-eigenvector. Thus the actual cycle has length exactly seven, with a unique exterior site z_v, and the projection of h_v onto coordinates outside Y is a nonzero multiple of e_{z_v}. This conclusion is valid also when the full spectator eigenvalue coincides with an eigenvalue on U: no separation of full eigenvalues was presumed.

## 3. All migrations use one exterior site, outside the opposite support

Project K onto coordinates outside Y. Its kernel is K intersect R^Y=span(q), so its image has dimension two. That image contains p, whose support X has at least six sites. It contains every singleton direction e_{z_v} just derived for v in X.

If two distinct singleton directions occurred, they would form a basis of the two-dimensional image, forcing p to have at most two nonzero coordinates. Hence z_v=z is independent of v. Moreover z cannot be in X, because the argument for deletion v=z would then require the extended eigenvector h_z to have a nonzero z-coordinate while it vanishes at its omitted coordinate. Thus z lies outside X union Y.

Fix one h=h_v. It is supported in Y union {z}, disjoint from X. It is independent of q, since its coordinate at z is nonzero. Together p,q,h span the entire three-dimensional K. In particular K intersect R^X=span(p), and the projection of K onto coordinates outside X is span(q,h). Every vector in the latter subspace is balanced (its coordinate sum is zero), because q and h are full invisible vectors and both are supported outside X.

## 4. Reverse deletion contradicts the singleton migration

Interchange X,Y. We now know the opposite support X is minimal in K. Every deleted vertex i in Y yields the same two-pair upper budget and the same one-cycle lower bound. Consequently |X|=6, and the equality case of section 2 supplies a nonzero full invisible eigenvector h'_i supported on X plus at most one exterior site. Its exterior projection cannot be zero, because then h'_i would be a multiple of p, which is not an eigenvector.

But this nonzero single-coordinate projection lies in span(q,h), by section 3, and every vector of that subspace has coordinate sum zero. No nonzero singleton vector is balanced. Contradiction.

This rules out every invariant rank-two difference under the stated k=3 and distinct-response hypotheses. The proof allows arbitrary involutive behavior of actual card isomorphisms on the other sites and does not condition on a prescribed total graph order, simple full spectrum or distinct full non-main eigenvalues.

## Prior art and verification

The [ProofAtlas working record, August 2026](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) explicitly identifies the decoupled (invariant) and one-sided coupled walk-corank-three branches and repeated invisible-eigenspace/permutation bounds. Its open finite-core task requests a treatment allowing arbitrary collars and both sides' deletions. This is substantial prior conceptual overlap, not a claim that those methods originate here. Fresh direct reading found that record still describes the corresponding finite-core bridge as open/audit-sensitive; its full retained equations are not available in the reader-facing record. The specific argument above uses saturation of the skew-rank bound to locate a full invisible eigenvector, and forces a common singleton migration via the dimension of the exterior projection. Exact priority remains uncertain. The direct PDFs [Zhu–Yue arXiv:2609.36895v2](https://arxiv.org/pdf/2609.36895) and [Farrugia arXiv:2612.33579v1](https://arxiv.org/pdf/2612.33579) concern corank-two walk-matrix equivalence rather than ordinary deck equality. [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/) provides classical deck spectral extraction. No accepted general Kelly–Ulam resolution found in bounded current searches.

Self-audit: the two-dimensional budget is for the invariant switch range; U is A-invariant and its nonzero cross entry ensures no eigenvector vanishes at an active coordinate. One-dimensionality of the first support follows by disjointness and dimension, not by genericity. Compression follows actual permutation cycles even when they migrate through unchanged sites. Equality of skew ranks proves a range inclusion without assuming the two summands' ranges are orthogonal. The doubled eigenspace is indeed the entire range of skew(R), since all other invisible spaces have dimension one and R fixes the card walk space. Extension by zero satisfies the missing row through the apex constraint. The single migrated coordinate is required nonzero since q is not an eigenvector, and projection dimension two proves it is common across all omitted vertices on X. Its exclusion from X uses deletion at that very site. The opposite projection is balanced because the basis q,h is entirely outside X. Neither p nor q can be an eigenvector. No independent review is claimed; the general conjecture and the coupled corank-three/repeated-response remainders are unresolved.
