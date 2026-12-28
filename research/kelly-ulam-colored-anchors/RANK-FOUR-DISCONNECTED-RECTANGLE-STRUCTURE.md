# Disconnected rank-four switches have only matching invisible couplings

28 December 2026. Structural partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This treats the branch in which the signed support of a rank-four matched adjacency difference has two nontrivial components and the full walk corank is four. Local cubic resolvent moments classify its invisible coupling exactly. An ordinary-card pruning result is given for the one-cross-coupling, distinct-response branch. No general rank-four or reconstruction conclusion. Self-audited only; no independent review, formal verification or priority claim.

## 1. Two independent signed rectangles

Let G,H be simple graphs with the same ordinary vertex-deleted deck, aligned by a matching of deleted card occurrences. A,A' denote the aligned adjacencies, K the common all-ones walk supplement, D=A'-A. Assume dim K=rank D=4 and the signed graph of D's nonzero offdiagonal entries has two nontrivial connected components, ignoring isolated rows.

By the rank-two signed structure (or [Stanić's rank-at-most-four classification, Thm 4.3](https://amc-journal.eu/index.php/amc/article/download/3666/2272)), each component must have rank two: each nonzero symmetric zero-diagonal component has rank at least two, and ranks add. There are therefore disjoint signed support vectors p_1,p_2,p_3,p_4 in {0,-1,+1}^n with

```math
D=p_1p_2^T+p_2p_1^T+p_3p_4^T+p_4p_3^T.
```

All four supports X_i are nonempty and pairwise disjoint. The four signed vectors span range(D)=K, so all are balanced in signs by K orthogonal to ones. Write n_i=|X_i|; they are positive even. An orthonormal basis of K is u_i=p_i/sqrt(n_i). The matched adjacencies preserve K, agree on K-perpendicular and have the same full characteristic polynomial and matched resolvent diagonals by [ordinary deck extraction](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md).

In this basis let B and B' denote A|K and A'|K. The four diagonal entries a_i coincide. The mandatory entries are

```math
b_{12}=-\sqrt{n_1n_2}/2,\qquad b_{34}=-\sqrt{n_3n_4}/2,
\qquad b'_{12}=-b_{12},\quad b'_{34}=-b_{34}.
```

Indeed cross-rectangle entries of the original binary A on the switched support pairs are forced to (1-p_i(v)p_j(w))/2; balance removes the constant term on projecting onto u_i,u_j. The update reverses both coefficients. The four cross couplings between {1,2} and {3,4} are unchanged.

At every site of X_i the projected coordinate on K equals plus or minus u_i/sqrt(n_i). Since the full resolvents agree on K-perpendicular and have matched diagonal at those sites, it follows that the diagonal entries of (zI-B)^(-1) and (zI-B')^(-1) agree, in their common basis. Their Laurent expansions give (B^k)_{ii}=(B'^k)_{ii} for every nonnegative k and all i.

## 2. The cross-coupling graph is a matching

We prove the stronger exact classification for these four-dimensional rooted-spectral restrictions:

**Every vertex of {1,2} has at most one nonzero coupling to {3,4}, and conversely.** Conversely this matching condition suffices for equality of spectra and all diagonal resolvents for the four-dimensional restrictions when both mandatory entries change sign.

For a symmetric matrix B with diagonal a_i, expand

```math
(B^3)_{ii}=a_i^3+\sum_{j\ne i}(2a_i+a_j)b_{ij}^2
+2\sum_{j<k,\ j,k\ne i} b_{ij}b_{jk}b_{ki}.
```

The first two terms are unchanged by the two sign flips. Each three-element subset of the four basis sites contains exactly one of the flipped mandatory edges. Thus each corresponding triple product changes sign. Let t_j be the product of the three offdiagonal entries on the triple omitting j. Equality of the diagonal cubic moments is exactly

```math
\sum_{j\ne i}t_j=0\quad(1\le i\le4).
```

The matrix J_4-I_4 is invertible (eigenvalues 3,-1,-1,-1), so all four t_j vanish. Since both mandatory entries nonzero, no site in either pair can have two nonzero cross couplings to the other pair. This proves the matching condition, including the case when some of the four cross entries vanish.

For the converse the offdiagonal nonzero support of B consists of the two mandatory edges and a cross matching. With no cross edges it is two disjoint edges; with one it is a path on four sites; with two it is a four-cycle with the mandatory edges opposite. In each case diagonal signs epsilon_i can be chosen so that epsilon_1 epsilon_2=epsilon_3 epsilon_4=-1 and the sign product on every cross edge is +1: choose signs along the forest paths arbitrarily at one initial site each, and in the cycle the required sign products multiply to +1, so the assignment closes. Then B'=S B S with S=diag(epsilon_i). This implies equality of both four-dimensional spectra and corresponding diagonal resolvents, and extends to a full orthogonal conjugator identity on K-perpendicular. This equivalence concerns the rooted-spectral condition; it does not imply full ordinary deck equality by itself.

Any assignment that negates exactly two support lines of size two gives a genuine graph isomorphism: on each balanced two-site line its reflection is the literal transposition of those sites. Extending by identity preserves all other coordinate directions, so the product is a permutation. The assignments necessarily negate one line in each mandatory pair. We do not infer ordinary card matching under a different label alignment from an arbitrary graph switch.

## 3. Path branch with globally distinct full responses

Assume one cross coupling is nonzero. Relabel within the mandatory pairs so the only cross edge is 2-3. Then B is a real symmetric tridiagonal matrix along 1-2-3-4, with all three successive offdiagonal coefficients nonzero. The sign conjugator Q on the full space is the reflection negating span(p_2,p_3) and fixing its orthogonal complement. It fixes all coordinates on X_1 and X_4; it conjugates A to A'.

We establish the following necessary ordinary-deck conditions under the additional assumption of pairwise distinct full all-ones rational responses:
- n_2=n_3=4;
- every actual card isomorphism for an omission from X_1 or X_4 has exactly two non-involutory cycles, each a four-cycle, with those eight sites precisely X_2 union X_3 and all other cycles fixed points or transpositions;
- on each four-cycle, p_2 and p_3 have opposite values at opposite positions (zero counts as zero); the two cycles are either one on each full middle support or two mixed cycles, each with two opposite sites from each support;
- the unchanged induced graph on the middle eight sites has a genuine automorphism U supplied by each such endpoint card. Its nonreal space is the direct orthogonal sum L direct sum U L, where L=span(p_2,p_3), and its adjacency has identical restrictions on the two spaces via U.

For the following proof, distinct full responses imply n_i>=4 for each i: any n_i=2 yields a balanced two-site line in K containing e_v-e_w, whose presence is exactly equality of their full walk rows. Conversely any two-site difference in K belongs to one such line because the supports are disjoint and individually balanced. We only need the forward implication.

Every eigenvector of B is nonzero at both path endpoints: if its first coordinate were zero, the first row eigenvalue equation forces the second coordinate zero, and the nonzero tridiagonal couplings force the third and fourth zero successively; reverse for the last. The same recurrence gives each eigenspace dimension at most one since the first coordinate determines all others for a fixed eigenvalue. Thus at any omitted v in X_1 or X_4 no full invisible eigenvector vanishes there.

For the old v-deleted card, every invisible eigenspace has dimension at most one. Otherwise choose a nonzero eigenvector there orthogonal to the apex-neighbor row, which is one linear constraint in a space of dimension at least two. Extending by zero at v would give a full invisible eigenvector vanishing at v, impossible. No assumption about the full card spectrum is made. Q fixes e_v and ones, hence its survivor block Q_0 conjugates the actual cards. For every actual old-to-new card permutation U let R=Q_0 U. It is orthogonal, commutes with the card and fixes its walk space, and is symmetric by the one-dimensional invisible eigenspaces. Thus

```math
U-U^T=(Q_0-I)R-R(Q_0-I)
\quad\Longrightarrow\quad \operatorname{rank}(U-U^T)\le4
```

because Q_0-I has rank two.

The full resolvent difference E'-E is cross-only between the two Q sign groups (on K), and zero on K-perpendicular. Omitting v in X_1, its row changes are exactly supported on Y=X_2 union X_3. Indeed the B resolvent entries from index 1 to indices 2 and 3 are nonzero rational functions (their first nonzero Laurent coefficients are the unique shortest path products b_12 and b_12 b_23), and conjugation by the diagonal sign matrix reverses them; indices 1 and 4 have the same sign and do not change. The same argument holds for omissions from X_4. Every middle actual vertex therefore has a changed local paired point, and every site outside Y has unchanged paired points. Distinct full responses mean all associated full-vertex lines have distinct slopes, as in [the paired-card intersection lemma](RANK-TWO-LINE-INTERSECTION-CYCLES.md).

Compress cycles of the actual permutation U through unchanged local paired points. A one-cycle on Y is impossible because its pair changes, and a two-cycle is impossible because its two distinct full lines intersect in one point, not two. We only need length at least three; we do not assert parity for a mixture of the two rational factors. Consequently every changed site lies in an actual non-involutory cycle. At most two nonreal eigenvalue pairs of U imply at most eight sites lie in such cycles, with equality only for two four-cycles. Since |Y|=n_2+n_3>=8, equality holds, forcing n_2=n_3=4, exactly the stated two actual four-cycles on Y, and no outside migrants.

## 4. Saturation and the middle induced graph

The rank bound is saturated: rank(U-U^T)=4. Thus range(Q_0-I)=L is contained in the skew range N=range(U-U^T), since the sum decomposition consists of two rank-two terms, and the four-dimensional sum of their ranges equals N. Both p_2,p_3 consequently have opposite values at opposite sites of each actual four-cycle, which is exactly the nonreal plane condition. Because their supports are disjoint, the only possibilities are a pure four-cycle on one entire support (then the other cycle is pure on the other support), or both cycles mixed with two sites of each support occupying opposite positions. Each pair of nonzero entries on a mixed cycle is oppositely signed.

Both graphs have the same induced adjacency A[Y] on Y, because the two changed mandatory blocks are X_1-X_2 and X_3-X_4, disjoint from the middle induced pair. The actual permutation maps Y onto itself, so its survivor restriction on Y is an automorphism of that common induced graph. In addition L is invariant for A[Y]: from the full K action, A p_2 and A p_3 have their middle-coordinate restrictions in L, since p_1,p_4 vanish there.

On N the actual U is an orthogonal quarter turn on each four-cycle, hence U^2=-I. Since U=Q_0 R and R symmetric, Q_0 U Q_0=U^T. Both Q_0 and U preserve N (Q_0 negates its subspace L and fixes the perpendicular directions). For h in L, Q_0 h=-h and U^T h=-U h on N; the identity gives

```math
Q_0 U h=U^T Q_0 h=-U^T h=U h.
```

Thus U L is in the +1 space of Q_0 inside N, namely the orthogonal complement of L in N. The two spaces each have dimension two, so N=L direct sum U L orthogonally. The induced matrix A[Y] commutes with U as an actual automorphism. Therefore it preserves U L and on it has the same orthogonal-conjugate two-dimensional restriction as on L. This is an exact extra constraint on the eight-site induced graph, not an assertion that U is a full graph automorphism or that the unchanged exterior is fixed.

## 5. Scope and audit

The first two sections classify the diagonal rooted-spectral four-dimensional restriction of every ordinary deck ambiguity with two disconnected rank-two signed rectangles, under D full rank on K. The source signed-matrix classification is prior work of [Stanić, 2026, Thm 4.3](https://doi.org/10.26493/1855-3974.3666.43a); the earlier rank-two and higher-rank spectral directions are credited to [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/). The cubic moment coupling restriction and the endpoint-card pruning concern the two matched original simple graphs, not the signed support in isolation. Current bounded primary searches did not find an accepted general reconstruction result, and priority of these precise consequences is uncertain.

Self-audit: four support factors are orthogonal and balanced by range(D)=K. Their projected coordinate lines make diagonal moment equality for B exact, not just cospectrality. Each triple contains one flipped edge because the two edges are disjoint and the basis has exactly four sites; zero triple products follow from an invertible four-by-four incidence matrix. The matching converse is a diagonal sign conjugation on K only, not a proof of ordinary deck equality. For path endpoints the tridiagonal recurrence handles all diagonal values and all simple/repeated full graph spectrum outside K. The residual card symmetry follows from invisible eigenspace simplicity and actual isomorphism, not arbitrary profile matching. The changed paired support is determined by nonzero shortest-path resolvent coefficients; both direct and distance-two changes included. Multiple rational factors do not give an unproved even-cycle constraint. The support bound uses the actual permutation nonreal pairs and distinct full slopes to exclude short compressed cycles. Saturation locates the movement plane in the actual skew range. Automorphism of the middle induced graph is valid only after excluding all migrants; the two isomorphic restrictions follow from actual commutation and the exact relation Q_0 U Q_0=U^T. The remaining path branch, the zero/two-cross cases, repeated rows, other signed cores and rank-two alternative remain open. Keep on research.
