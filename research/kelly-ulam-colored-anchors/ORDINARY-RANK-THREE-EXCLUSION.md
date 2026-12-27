# Ordinary hypomorphism excludes every rank-three adjacency difference

**27 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** This strengthens [RANK-THREE-COUPLING-OBSTRUCTION.md](RANK-THREE-COUPLING-OBSTRUCTION.md) by removing its invariant-subspace hypothesis entirely. The proof needs only the ordinary deck's local degree and triangle data. Self-audited, not independently reviewed or formalized; the general conjecture remains open.

## Theorem

Let G,H be simple graphs on the same labeled vertex set, with equal degree and equal number of triangles incident to each corresponding vertex. Then the real rank of A(H)-A(G) cannot be three.

Consequently, for any two ordinary hypomorphic graphs of order at least three, under **every** bijection identifying their corresponding deleted cards, their adjacency difference has rank zero, two, or at least four. No hypothesis on spectral rank, colors, distinct vertex fingerprints or invariant residual subspaces is needed for this exclusion.

## 1. Signed tripartite structure and sign balance

Write Delta=A(H)-A(G). It is symmetric, zero diagonal, and has entries in {-1,0,1}. Suppose its real rank is three.

Here is the required rank structure, with the classical rank-three signed-graph results credited below. Factor Delta=Z J Z^T where Z has three independent columns and J is a real nonsingular symmetric signature matrix. The trace-zero condition forces indefinite signature, up to reversal (2,1). Each nonzero row z of Z is isotropic. Two such isotropic vectors have zero J-pairing exactly when proportional: normalize the time coordinate to one (it is nonzero for a nonzero null vector); the other two coordinates lie on a unit circle and their pairing vanishes exactly when the dot product is one. Thus the active vertices fall into classes of proportional rows. The changed-edge pattern is complete multipartite on these classes. Isolated zero rows of Z correspond exactly to zero rows of Delta.

There are at least three parts because the row space of Z has dimension three. If there were at least four, choosing one vertex from four different parts would give a four-by-four principal matrix with all offdiagonal entries +/-1 and zero diagonal. The determinant expansion has three terms of +1 from pair-of-transposition permutations, and six signed four-cycle terms in three reversal pairs. It is odd, of the form 3-2(epsilon_1+epsilon_2+epsilon_3), and cannot vanish. This contradicts rank three.

Hence there are exactly three nonempty disjoint parts X_1,X_2,X_3. Within each part the row factors are proportional, with constant absolute scaling since cross-part entries have absolute value one. Normalize to three vectors p_i supported on X_i, with coefficients +/-1 there, and signs eta_ij in {-1,1}, such that

```math
\Delta=\sum_{i<j}\eta_{ij}(p_i p_j^T+p_j p_i^T).
```

The three p_i form a basis of range(Delta) (the above symmetric three-by-three coefficient matrix has determinant 2 eta_12 eta_13 eta_23, nonzero). Equal corresponding degrees give Delta times the all-ones vector equal to zero. Since Delta is symmetric, this vector is orthogonal to range(Delta). Consequently each part X_i contains equal numbers of positive and negative p_i signs. Write n_i=|X_i|; every n_i is positive and even. Let X be their union and Z_0 its complement. Every changed edge has both endpoints in X, in two distinct parts.

## 2. Triangle count on the active union changes by a nonzero amount

For u in X_i and v in X_j, i!=j, every cross entry of Delta is +/-1. Since A(G),A(H) are binary, their edges across these parts are exactly complementary checkerboards:

```math
A(G)_{uv}=\frac{1-\eta_{ij}p_i(u)p_j(v)}2,qquad
A(H)_{uv}=\frac{1+\eta_{ij}p_i(u)p_j(v)}2.
```

Edges within each part are unchanged.

Count triangles within X by how many parts they occupy.

- Triangles entirely within one part are unchanged.
- For a triangle occupying two parts, fix the edge whose two ends u,w are in the same part X_i. If p_i(u) and p_i(w) have opposite signs, no third site in X_j is adjacent to both in either graph. If their signs agree, the common-neighbor set in X_j is one sign half in G and the opposite sign half in H. Both have cardinality n_j/2. Thus all two-part triangle counts are unchanged.
- For a triangle with one vertex from each part, set epsilon_i=p_i(v_i). In G the three sign equations are epsilon_i epsilon_j=-eta_ij, and in H they are epsilon_i epsilon_j=eta_ij. The product of the three left sides is one. Exactly one set of sign equations is consistent, since eta_12 eta_13 eta_23 equals +1 or -1 and there are three negations. In the consistent case there are precisely two sign triples (choose epsilon_1 and solve the other two). Each has n_1 n_2 n_3/8 choices of vertices. Thus one graph has n_1 n_2 n_3/4 such triangles and the other has zero.

It follows that the signed change of the total number of triangles within X is

```math
t(H[X])-t(G[X])
=\eta_{12}\eta_{13}\eta_{23}\frac{n_1 n_2 n_3}{4}\ne0.
```

## 3. Local triangle data prevent any exterior compensation

Every triangle with at least two vertices in Z_0 is unchanged, as none of its edges can be a changed edge. For each z in Z_0, the number of triangles containing z is equal in G and H by hypothesis. Subtract the unchanged triangles containing z and another exterior vertex. The remaining triangles have z as their **unique** exterior vertex, so their counts for G and H agree for each z. Summing over z counts every triangle with exactly one exterior vertex once, without any multiplicity ambiguity.

Therefore the total change of all triangles meeting Z_0 is zero. The full triangle-count difference must be the nonzero change on X derived in section 2. But the total triangle count is one third of the sum of the local counts over all vertices, which are equal in the hypotheses. Contradiction. This proves the theorem.

The argument also gives a transparent interpretation of the earlier exterior-coupling identity: even without invariance, the relevant offdiagonal coupling comes only from vertices outside the active supports. Each such vertex has zero local triangle-count change, so that coupling cannot compensate the internal triangle defect.

## 4. Ordinary-deck and colored-deck consequences

For n>=4 the ordinary deck determines the total number of triangles by double counting: each triangle occurs in exactly n-3 cards. It determines the total number of edges similarly by dividing the sum of card edge counts by n-2. Under any bijection of card occurrences the missing vertex degree and its local triangle count equal the respective total minus the count in the matched card, so these data agree pointwise. Thus the theorem applies to every such hypomorphic alignment. For n=3 the matched degrees already determine the total and the graph; in any case a rank-three signed tripartite difference with all three parts sign-balanced would need at least six vertices, so rank three is impossible also there.

A symmetric zero-diagonal rank-one matrix is zero. In the complete persistent colored response setting the matched full b inventories imply B Delta=0, and hence rank Delta<=dim K. Combining the present result with [RANK-TWO-PROJECTIVE-LOCALIZATION.md](RANK-TWO-PROJECTIVE-LOCALIZATION.md) yields the following **noninvariant corank-three reconstruction criterion**:

- Use the complete persistent colored deck, whether initially provided or derived from an ordinary deck by the previous refinement.
- Assume b_i are individually distinct within each color; dim K<=3.
- Suppose every projective response class C has dim(K intersect coordinate-C)<2, or every such class has size at most five, or every class has dim(K intersect coordinate-C)<=2 and size at most seven.

Any nonzero difference would have rank two (rank one and three are excluded), but the earlier projective localization gives an invariant invisible cyclic subspace supported in one class, of dimension at least two and size at least six; if its dimension equals two then the class needs at least eight sites. The listed alternatives rule this out. **K itself need not be color-invariant.** The theorem is a sufficient criterion within the ongoing general problem, not a new resolution of the general Kelly–Ulam conjecture. The ordinary rank-three exclusion itself needs no response distinctness at all.

## 5. Extension to balanced signed multipartite switches

The triangle-count proof has an elementary more general form. Suppose Delta has any number r of disjoint active parts with balanced signs p_i, unchanged edges within each part, and complete signed checkerboard reversal between every pair of distinct parts as in section 2, with sign eta_ij. No rank assumption is needed. If there is equality of local triangle counts at every vertex, the same exterior cancellation and one-/two-part counts apply. The total triangle change must therefore satisfy

```math
\sum_{1\le i<j<k\le r}
\eta_{ij}\eta_{ik}\eta_{jk} n_i n_j n_k=0.
```

This is a necessary signed weighted triangle-cancellation condition. In particular if r>=3 and all products of the three signs are equal, the switch cannot be compatible with the pointwise triangle data. This includes rank three but is not a classification of the differences of higher rank.

## 6. Prior art and self-audit

[Fan–Du–Dong, The nullity of bicyclic signed graphs, arXiv:1207.6765v1 (2012), Theorems 2.3–2.4](https://arxiv.org/pdf/1207.6765) studies precisely the low-rank signed-graph pattern; complete tripartite structure and proportional signed rows are prior art. We gave a separate signature argument explicitly allowing opposite signs of proportional rows. [Grood et al. 2014, section 2](https://www.emis.de/ft/34536) treats the more general real zero-diagonal minimum-rank setting. [Godsil–McKay 1982](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf) is classical for cospectral switching. The specific contribution claimed here, subject to priority uncertainty, is ruling out the entire rank-three **adjacency difference** pattern using only degree balance and pointwise triangle equality, thereby removing the invariance assumption of our preceding coupling note. The [ProofAtlas graph-reconstruction working record, recorded August 5, 2026](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) already proposes excluding invertible ambiguity at walk corank three, and reports all-corank rank-two cyclic splitting. Credit that prior route: our elementary local-triangle argument is made for **any** matched simple-graph pair with equal degrees and local triangle counts, without an ambient walk-corank restriction. The public summary does not expose the full retained rank-three proof, so precise earlier overlap with this stronger scope or method remains uncertain. Targeted search did not verify an earlier theorem in this stated generality. Recent primary literature [Zinchenko 2026](https://arxiv.org/pdf/2611.13728) on two distinct card types and [Searns 2026](https://arxiv.org/pdf/2611.32711) on anchor-free trees still leave general reconstruction open.

Audit: real signature and trace exclude definite rank-three forms; all null-vector pairings vanish only for proportional vectors; the four-site complete signed matrix determinant has odd parity. Sign balance follows from the exact range of Delta, not from ordinary degree multiset without a matched labeling. Checkerboard edges across distinct parts are forced by the sign of each binary change. For two-part triangles, the fixed within-part edge remains unchanged and each compatible sign half has exactly equal size. The three-part contribution is nonzero with the indicated sign; exterior triangles with one exterior site are counted exactly once, and those with more are individually unchanged. Equal pointwise local triangle counts determine the total, even without a full-spectrum hypothesis. The ordinary deck yields the local matched counts for n>=4; rank-three balance excludes n=3 separately. The higher corank criterion uses the exact earlier rank-two localization and its hypotheses, not an unproved global reconstruction implication. No independent review, no formal verification, no priority claim. Keep on research pending consolidation.
