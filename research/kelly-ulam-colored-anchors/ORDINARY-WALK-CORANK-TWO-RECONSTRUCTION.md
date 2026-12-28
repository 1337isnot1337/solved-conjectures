# Ordinary graph reconstruction when the walk matrix has corank at most two

**28 December 2026. Consolidated partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** An independent written route to the corank-two conclusion previously proposed in the ProofAtlas working record (see attribution below). No priority claim. The unrestricted Kelly–Ulam conjecture is still open. Self-audited, no independent review or formal verification; not promoted to main.

## Theorem

Every finite simple graph G on n>=3 vertices whose standard all-ones walk matrix

```math
W_G=[\mathbf1,A_G\mathbf1,\ldots,A_G^{n-1}\mathbf1]
```

has rank at least n-2 is determined up to isomorphism by its ordinary multiset of vertex-deleted graphs. No simplicity condition on the full adjacency spectrum, individual walk-profile distinctness, external colors, or graph order bound is imposed.

This is an infinite structural subclass of the original conjecture, not the distinct inverse problem of determining G from W_G alone. The latter fails in general at corank two, as documented in Zhu–Yue and Farrugia.

## 1. Ordinary deck data and the possible two-line switch

Let H have the same ordinary vertex deck as G. Align its vertex labels with G by a bijection between the matched deleted card occurrences. Write A=A_G, A'=A_H after this alignment. From the ordinary deck, the characteristic polynomials of G and its complement are known (Tutte; see Hagos below), and for each matched card the characteristic polynomials of that card and its complement are known. Put

```math
E=(zI-A)^{-1},\quad b_i=\mathbf1^TEe_i,\quad a_i=E_{ii}.
```

The full ones transfer c=1^TE1 is recovered by the matrix determinant identity with the complement; the same identity recovers the card transfer c_{-i}. Cramer's rule gives a_i=p_{G-i}/p_G, and the block inverse deletion identity gives b_i^2=a_i(c-c_{-i}), whose rational square root is unique with leading term 1/z. Thus b_i and a_i agree for the two graphs at every matched vertex, with no assumed survivor labeling. Expanding at infinity recovers W_G=W_H, and their adjacency actions on the corresponding full walk space agree, including the next Krylov vector via the same rational response. For detail see the prior published [deck extraction](https://itsdavis.com/solved-conjectures/results/kelly-ulam-nonmain-spectral-width/proof/) and Hagos.

Let K be the orthogonal complement of that walk space. Both adjacency matrices preserve it, and Delta=A'-A is symmetric, zero diagonal, ternary and has range contained in K. If dim K<=1 then Delta=0, since a nonzero symmetric rank-one matrix cannot have zero diagonal. If dim K=2 and Delta is nonzero, its rank is two and its range equals K.

By the low-rank signed structure (also explicitly Zhu–Yue's reciprocal WQH characterization), there exist nonzero disjointly supported p,q in {0,+1,-1}^n such that

```math
\Delta=pq^T+qp^T,qquad K=\operatorname{span}(p,q).
```

An elementary factor proof writes the two nonzero eigenvalues of Delta as t,-t by trace zero; rotating the eigenvector basis yields Delta=fg^T+gf^T, zero diagonal forces disjoint supports, and each nonzero cross entry is +/-1, so rescale to signed factors. Both p and q are balanced in sign because they are orthogonal to ones. Let X=support(p),Y=support(q).

In the normalized basis p/||p||,q/||q|| of K, the restrictions of A and A' have equal diagonals and offdiagonal entries opposite and nonzero. Indeed across X,Y the old binary entries are (1-p_i q_j)/2 and new ones (1+p_i q_j)/2. The signed balance gives p^T A q=-||p||^2||q||^2/2. Hence the orthogonal reflection Q_q=I-2qq^T/||q||^2 conjugates A to A' (on K it flips only the cross entries; on K-perpendicular the adjacencies agree). The corresponding reflection Q_p also conjugates them. The full resolvent difference has zero diagonal by the matched a_i, and in the two-line restriction is cross-only of rank two, so T=E'-E=kappa(z)(pq^T+qp^T) with kappa nonzero.

If two full response columns b_i,b_j are equal then e_i-e_j is in K. Since K has disjoint balanced supports X,Y, each of size at least two, a two-coordinate vector in K is possible only when its nonzero support is one full signed support of size two. The corresponding reflection is precisely the permutation transposing those two vertices (balanced signs are opposite), so A,A' are isomorphic. This agrees with Farrugia's repeated-row classification, but follows here immediately. We may therefore assume all full b_i distinct when seeking a nonisomorphic deck mate. In that case both X,Y contain at least four vertices.

## 2. A card permutation has at most one nonreal eigenvalue pair

Fix v in X and let A_0,A'_0 be its matched deletion cards. Q_q fixes e_v, so its survivor restriction Q conjugates A_0 to A'_0, with rank(Q-I)=1 and Q fixing survivor ones. Actual deck equality supplies a survivor permutation P (old labels to new) such that P A_0 P^T=A'_0. Then R=Q P commutes with A_0, is orthogonal, and fixes ones. It therefore fixes the entire card walk space pointwise.

Let K_0 be the orthogonal complement of this card walk space. It is A_0-invariant. We claim each eigenspace of A_0 restricted to K_0 has dimension at most one. Otherwise choose a nonzero vector h in such an eigenspace orthogonal to the full apex neighbor vector from v (a single linear constraint in a space of dimension at least two). Extend h by zero at v. This extended vector is a full eigenvector, since its component in the v row is zero by the orthogonality, and all other rows are the card eigen-equation. It is orthogonal to full ones, so it belongs to K.

But A restricted to K is a symmetric two-by-two matrix with offdiagonal entry nonzero. Every nonzero eigenvector in K therefore has nonzero coefficients on both p and q. Its coordinate at v in X cannot be zero, a contradiction. The claim follows.

Since R commutes with A_0 and fixes the card walk space, it acts on each one-dimensional eigenspace of K_0 as +1 or -1. Thus R is symmetric, even if card eigenvalues coincide with main eigenvalues on the fixed subspace. The permutation P=Q R satisfies

```math
P-P^T=QR-RQ=(Q-I)R-R(Q-I),
\qquad \operatorname{rank}(P-P^T)\le2.
```

An orthogonal real matrix is diagonalizable over the complex numbers, and its skew part P-P^T=P-P^(-1) is nonzero exactly on its nonreal eigenvalues. Hence P has at most one conjugate pair of nonreal eigenvalues counted with multiplicity. For a permutation cycle of length ell this number is floor((ell-1)/2). In particular P has no cycle of length at least five and has at most one cycle of length three or four.

## 3. Actual card matching forces four active sites

Here are the paired-fingerprint constraints used from [RANK-TWO-LINE-INTERSECTION-CYCLES.md](RANK-TWO-LINE-INTERSECTION-CYCLES.md), with the needed arguments recalled to make the closure transparent.

For v in X, the card local fingerprint of every surviving site outside Y is identical in the two candidates because T_vi=0 there. For i in Y define

```math
s_i=b_i/b_v,\qquad t_i=E_{vi}/a_v,\qquad
r_i=s_i-t_i,\quad d_i=a_i-a_v t_i^2,\quad w_i=d_i/a_v+r_i^2.
```

The primed card uses t'_i=E'_vi/a_v. The actual local ones response is b_v r_i and the local resolvent diagonal equals d_i by the block inverse formula. Thus the paired coordinates (r_i,w_i) are genuine card isomorphism invariants computed at each site. For every full site i both its old and new card points lie on the line

```math
w=2s_i r+a_i/a_v-s_i^2,
```

and are distinct on Y because t'_i-t_i=kappa p_v q_i/a_v is nonzero. The lines have pairwise distinct slopes since all b_i distinct.

Consider any permutation cycle of the genuine card isomorphism P that meets Y. Compress it by deleting unchanged sites outside Y. The resulting cycle on changed sites still pairs each old point to the next new point: at each intervening unchanged site its new point equals its old point. A compressed one-cycle is impossible because a site's own two points differ; a two-cycle is impossible because two distinct nonparallel lines have just one common point. Summing the r-coordinate differences around each compressed cycle gives zero, so the number of q-positive and q-negative sites is equal (all differences are a common scalar times q_i). Each compressed cycle therefore contains at least four changed sites.

Section 2 permits at most one actual permutation cycle of length four and none longer. Because Y is nonempty, exactly one such cycle must contain every changed site, and it has no room for any intervening unchanged sites. Thus |Y|=4. Repeat with an omitted vertex in Y and the other reflection Q_p to get |X|=4.

It remains to exclude this signed four-by-four switch using the two-sided paired-card data. This is not inferred merely from the existence of a four-cycle or from the fact that the full walk matrix has distinct rows.

## 4. Eliminate four-site supports

For clarity we include the complete necessary algebra in this small-support conclusion. The argument works over the rational field in z. Set lambda_i=b_i (or choose any common scalar normalization), so s_i=lambda_i/lambda_v, theta_v=a_v/lambda_v^2. For two full sites define D_ij=(a_i-a_j)/(lambda_i-lambda_j). Their two lines in the v-card intersect at

```math
a_v r_{ij}=\frac{\lambda_v}{2}
 [\theta_v(\lambda_i+\lambda_j)-D_{ij}].
```

Since the actual card match on Y is a four-cycle pi_v, old point i and new point pi_v(i) meet at this intersection. The new point i is the intersection with its predecessor. Thus r_i-r'_i=t'_i-t_i and the difference of intersection abscissae gives

```math
\theta_v L_{\rho_v}-M_{\rho_v}
=2\kappa q/\lambda_v,
\quad
L_i=\lambda_{\rho_v(i)}-\lambda_{\rho_v^{-1}(i)},
\quad
M_i=D_{i,\rho_v(i)}-D_{i,\rho_v^{-1}(i)}.
```

Here rho_v=pi_v for p_v=+1 and its inverse for p_v=-1 is the normalized cycle. Each cycle separately has sum q_i lambda_i=0 as well as sum q_i=0: use the sum of differences of the w-coordinate, w_i-w'_i=2s_i(t'_i-t_i), paired around the cycle. No arbitrary choice of survivor adjacency labels is needed for these equations.

The full degrees in Y are balanced by sign at every degree level. To see this, cancel unchanged local degree occurrences, compare the old and new local degrees d_G(i)-(1-p_v q_i)/2 and d_G(i)-(1+p_v q_i)/2, and let h_k be the difference in counts of + and - signs at full degree k. Equality of the local histograms gives h_k=h_{k+1}; finite support forces h_k=0. Further a paired transition of old i to new pi_v(i) gives

```math
d_G(i)-d_G(\pi_v(i))=-p_v(q_i+q_{\pi_v(i)})/2.
```

Hence a cycle cannot jump across a missing degree level.

If the four vertices Y all have equal degree, pi_v, and also rho_v, must alternate signs. There are exactly two possible alternating four-cycles on two positive and two negative sites. Since X has four sites, two distinct omitted vertices v,h must have the same normalized cycle rho. Their theta values must differ, for otherwise the row equations and nonzero kappa force lambda_v=lambda_h. Subtract the equations to get L_rho=k q with nonzero scalar k. On a four-cycle L has opposite signs at opposite sites, since L_{rho^2(i)}=-L_i. This contradicts the alternating q signs, which are equal at opposite sites. Thus a common full degree is impossible.

If Y has two different full degrees, sign balance requires one positive and one negative at each. If not adjacent degrees, the cycle cannot jump the gap and each level has only two sites, impossible. So the only remaining possibility is two adjacent degrees. Write their labels L+,L-,H+,H-, H=L+1. For p_v=+1, old local degrees are L,L-1,L+1,L and new ones L-1,L,L,L+1 in that ordering. The unique permitted full cycle without two-cycles is L- -> L+ -> H+ -> H- -> L-. For p_v=-1 the unique permitted cycle is the inverse. Thus all v in X have a single common normalized cycle on Y.

The same alternatives apply to X. Since the equal and nonadjacent degree possibilities were already excluded, **also all omitted i in Y have a single common normalized cycle on X**. Below we show these common cycles are impossible by symmetry of the average resolvent, which completes the proof.

Use the row equations for two distinct v,h in X with shared rho to obtain L=k q, M=d q and k nonzero. Put C=d/k. The adjusted secant D_ij-C(lambda_i+lambda_j) is the same value B_Y on each edge of the cycle on Y, so integrating the secants as finite differences along the cycle gives

```math
a_i=A_Y+B_Y\lambda_i+C\lambda_i^2\quad(i\in Y).
```

The common row equation for all v in X gives

```math
a_v=B_X\lambda_v+C\lambda_v^2,\qquad B_X=2\kappa/k\ne0.
```

In the reverse card omitting any i in Y, let sigma_i be a normalized four-cycle on X. (The preceding degree argument fixes it, but its constancy is not required for the following contradiction.) The secants on X have the exact formula D_vh=B_X+C(lambda_v+lambda_h). Thus the reverse row equation is (theta_i-C)L_sigma=2 kappa p/lambda_i. In particular D_i=lambda_i(theta_i-C) is nonzero, and opposite sites of its cycle have opposite signs, by L_{sigma^2(v)}=-L_v.

Let N_Y(i)=lambda_rho(i)+lambda_rho^(-1)(i), N_X(v)=lambda_sigma(v)+lambda_sigma^(-1)(v) for this fixed omitted i. The average full resolvent F=(E+E')/2 has two expressions. Average the old and new abscissae for the site i in the v-card; their intersections are with its two cycle neighbors, so the intersection formula and the quadratic a on Y give

```math
F_{vi}=a_v\Big(\lambda_i/\lambda_v-\tfrac12(r_i+r'_i)\Big)
=C\lambda_v\lambda_i+\frac{B_Y\lambda_v}{2}
 +\frac{B_X}{4}(2\lambda_i-N_Y(i)).
```

Reverse v,i using the quadratic a on X to obtain

```math
F_{iv}=C\lambda_i\lambda_v+\frac{B_X\lambda_i}{2}
 +\frac{D_i}{4}(2\lambda_v-N_X(v)).
```

Since F is symmetric, equating these gives

```math
D_i N_X(v)=2(D_i-B_Y)\lambda_v+B_X N_Y(i).
```

For opposite sites v,h of its four-cycle sigma_i, the neighbor sums coincide and lambda_v!=lambda_h. Subtracting forces D_i=B_Y, nonzero. The equation therefore says N_X is constant on X. For a four-cycle with consecutive distinct values x_1,x_2,x_3,x_4 this is x_1+x_3=x_2+x_4. Yet the independent cycle-wise signed lambda balance, with opposite sites of opposite p signs, gives either x_1+x_2=x_3+x_4 or x_1+x_4=x_2+x_3. Either combined with the neighbor-sum equality forces two values to coincide, contradiction.

This excludes the last nonisomorphic corank-two mate. Together with the repeated-row isomorphism and ranks zero/one, the stated theorem follows.

## 5. Broader multiplicity budget

The preceding eigenvalue argument gives a useful quantitative criterion beyond corank two. For an invariant rank-two signed switch with distinct b and full ordinary walk corank k, take v in X. In its card's ordinary invisible space K_0, let m_mu denote the multiplicity of each eigenvalue mu of A_0 restricted there. Each mu eigenspace has a subspace of dimension at least m_mu-1 orthogonal to the apex neighbor vector, giving that many full invisible eigenvectors extended by zero at v. Their direct sum S is A-invariant and lies in K; every vector of S has v coordinate zero. The two-line full switch space U=span(p,q) is also A-invariant, and has no nonzero eigenvector vanishing at v, as in section 2. Thus S intersect U=0: a nonzero common invariant subspace of symmetric A would contain an eigenvector. Consequently

```math
\sum_{\mu:m_\mu>0}(m_\mu-1)\le k-2.
```

On K_0 the commuting orthogonal R can have at most sum floor(m_mu/2) conjugate nonreal pairs, and on the walk space it is identity. The rank triangle inequality for P-P^T=(R-R^T)+(Q-I)R-R^T(Q-I) gives the bound

```math
\#\{\text{nonreal conjugate eigenvalue pairs of }P\}
\le 1+\sum_\mu\lfloor m_\mu/2\rfloor\le k-1.
```

On the other hand each compressed signed-switch cycle uses >=4 sites of Y and even size, by the paired-fingerprint argument. If m=|Y|, the actual permutation cycles meeting Y give at least m/2-floor(m/4) nonreal pairs (a cycle containing e even changed sites has length at least e and hence at least e/2-1 pairs). If the signed factor q is minimal for a constant response relation supported within Y, compression has only one cycle because each cycle gives a separate such relation. Then the lower bound is m/2-1. Combining yields the structural necessary inequalities

```math
m/2-\lfloor m/4\rfloor\le k-1,
\qquad m\le 2k\ \text{if the support is minimal}.
```

Reverse the roles for X. In particular when k=3 and the rank-two range is invariant, the earlier six-site support lower bound requires each active support to contain six or eight sites; at least one support is minimal (their disjoint invisible coordinate subspaces have total dimension at most three), so at least one has exactly six. This is only a necessary support restriction for the invariant rank-two part; no claim of corank-three reconstruction in general. The budget does not bound graph order.

## 6. Prior-art record and exact scope

- The [ProofAtlas graph reconstruction working record, source dated August 5, 2026](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) already reports an audit-sensitive proposed walk-corank-two closure, including common-target, migration, cyclic-splitting and repeated-spectrum permutation bounds. Its full retained proof is not accessible in the reader-facing record; exact equivalence of its earlier argument and the present closure is unverified. **Do not claim first proof or priority over that work.** This document gives an independently derived, explicit paired-fingerprint line-intersection and skew-rank route to that proposed partial theorem.
- [Zhu–Yue, A Characterization of Walk-Matrix Equivalence at Corank Two via Reciprocal WQH Switching, arXiv:2609.36895v2 (October 6, 2026), Theorems 1.1–1.2](https://arxiv.org/pdf/2609.36895) establishes the reciprocal switch classification and nonisomorphic same-walk-matrix examples. It does **not** assert equality of ordinary vertex-deleted decks. The file was read directly; the word deck does not occur. We do not claim its signed two-line normal form or reflection as new.
- [Farrugia, Explicit Reconstruction of Graphs from Walk Matrices of Corank Two, arXiv:2612.33579v1 (December 20, 2026)](https://arxiv.org/pdf/2612.33579) gives an explicit nine-class walk-matrix inversion and the isomorphic repeated-row characterization. It likewise concerns W rather than ordinary vertex-deleted decks; deck does not occur in the full paper. Credit the repeated-row case and the earlier Liu–Siemons results cited there.
- [Hagos 2000](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf/) establishes generalized polynomial-deck extraction; [Wang–Wen–Guo 2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) treats generalized rooted orthogonal equivalence and almost-controllable-card reconstruction. [Fan–Du–Dong 2012](https://arxiv.org/pdf/1207.6765) treats signed rank-two and rank-three structure. These are distinct prior results.
- Bounded fresh searches of the exact full ordinary-deck corank-two statement, authors' cited routes and current open-problem records found no accepted general resolution or independently verified identical closure. This is not exhaustive and the prior ProofAtlas proposal prevents a novelty assertion without direct comparison. General Kelly–Ulam remains open.

## 7. Self-audit checklist

1. Vertex matching is derived from actual card occurrences; b and a are canonically matched full functions. No claim a local vertex in one card has its global label before completion.
2. K is ordinary walk-orthogonal and A-invariant; rank two forces range exactly K. Signed disjoint factorization and binary cross form require degree balance, supplied by K perpendicular to ones. The repeated-row reflection is a literal permutation, not a generic orthogonal similarity mistaken for isomorphism.
3. The card K_0 simplicity proof uses only eigenvectors orthogonal both to ones and the apex neighbor vector. Extended eigenvectors lie in full K; the cross coefficient in its two-line restriction is nonzero, so none of its eigenvectors vanishes at an active omitted vertex. Repeated card eigenvalues involving one main direction do not undermine the simplicity of the restricted K_0.
4. P is a genuine card isomorphism; R=QP fixes the entire card walk space. P-P^T rank counts nonreal eigenvalues with multiplicities for a real orthogonal P. Every actual cycle meeting Y can be compressed through unchanged paired points, so no hidden assumption that it preserves Y is required. The signed balance excludes all compressed length three cycles; with skew rank at most two there is exactly one length-four actual cycle containing all four Y sites.
5. Line slopes distinct by full b distinctness. Intersection abscissae computed exactly; normalizing by inverse cancels omitted sign. Histogram degree balance and two-cycle impossibility give the enumerated degree level alternative without an exhaustive graph search. For one degree level at most two normalized cycles; repetition contradicts opposite-pair sign behavior. Two adjacent levels force the same normalized cycle.
6. Common normalized cycle produces quadratic a at all sites on each side; reverse line equation ensures D_i nonzero. Both average resolvent expressions concern the same full entry by symmetry. The opposite pair neighbor sum equality and signed cycle sum force a repeated lambda, contradiction. All divisions have nonzero rational denominators.
7. The generalized budget only asserts a bound in the invariant rank-two case. S intersect U=0 uses invariance of both and the no-eigenvector-zero-at-v property, not merely one coordinate vanishing in a two-dimensional space. No claim for noninvariant rank-three residual remainders or higher rank.
8. This is a direct written self-audit, not independent review. The publication gate remains unmet. Keep this consolidated partial theorem on research and continue investigating the unrestricted conjecture.
