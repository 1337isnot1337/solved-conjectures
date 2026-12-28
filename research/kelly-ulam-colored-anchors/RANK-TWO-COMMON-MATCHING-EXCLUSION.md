# No common normalized card matching for an invariant rank-two switch

**28 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Strengthens [RANK-TWO-LINE-INTERSECTION-CYCLES.md](RANK-TWO-LINE-INTERSECTION-CYCLES.md) using symmetry of the average full resolvent. The ProofAtlas earlier common-target and cyclic-splitting routes are credited. Self-audited only; independent review and formal verification absent; no claim of general reconstruction.

## 1. Exact statement

Use the complete persistent colored deck and distinct full response columns b within each color. Suppose there is a nonzero rank-two adjacency ambiguity with A-invariant difference range. By the earlier projective localization, its full resolvent difference is

```math
T=E'-E=\kappa(pq^T+qp^T)
```

with nonzero rational kappa, disjoint signed supports X,Y, p_i,q_i in {+1,-1} on those supports, all inside one projective response class. Write b_i=lambda_i b_* on that class and a_i=E_ii=E'_ii. The lambda are nonzero, pairwise distinct rational functions.

For any v in X an old-to-new paired-point matching on Y exists, as in RANK-TWO-LINE-INTERSECTION-CYCLES. Normalize its permutation by keeping it if p_v=+1 and inverting it if p_v=-1. Call the normalized permutation rho_v. Inverting reverses the signs of both line-intersection differences; the exact row equation on any invariant subset of this permutation therefore becomes

```math
\theta_v L_{\rho_v}-M_{\rho_v}
=\frac{2\kappa}{\lambda_v}q,
\quad \theta_v=a_v/\lambda_v^2,
```

where L_i=lambda_rho(i)-lambda_rho^(-1)(i) and M_i=D_i,rho(i)-D_i,rho^(-1)(i), D_ij=(a_i-a_j)/(lambda_i-lambda_j). The previous cycle balances and no-one/no-two-cycle rule hold also after normalization. The roles X,Y can be reversed, normalizing by q on the omitted side.

**Common-matching impossibility.** There cannot be a fixed nonempty Y_0 subset Y and a permutation rho of Y_0 that is an available normalized matching on Y_0 for *every* omitted v in X, with Y_0 preserved by the matching. Different full matchings may have different behavior outside Y_0. More generally, the same impossibility applies to a fixed X_0 subset X with at least two elements and a common normalized matching on Y_0 for every v in X_0, if each omitted i in Y_0 also admits a normalized matching preserving X_0 on the opposite side.

The last condition is important: no agreement of graph isomorphisms or recognizable survivor labels is asserted. Here we need only the true paired-site multisets and existence of the indicated bijections.

## 2. Common matching forces quadratic fingerprints

Use X_0=X in the first version, otherwise the specified X_0. Choose distinct v,h in X_0. If their theta values agree, the common row equation gives 1/lambda_v=1/lambda_h, contradiction. Thus theta_v-theta_h is nonzero. Subtracting the two equations shows

```math
L_\rho=kq,\qquad M_\rho=dq
```

on Y_0, for scalars k,d in the rational field, with k nonzero (the same distinctness makes the right-side difference nonzero). Let C=d/k. By the repeated-permutation proof in RANK-TWO-LINE-INTERSECTION-CYCLES, each cycle of rho has length four and opposite sites have opposite q signs. For completeness, the equation L=kq gives a closed parity-subsequence walk with exact steps +/-k among distinct lambda; each parity subsequence can have only two sites, since a distinct-site integer unit-step cycle of length greater than two is impossible.

Choose one such cycle Y_1 of rho. For any consecutive pair i,j on it, D_ij denotes its diagonal secant. The equations M=C L give

```math
D_{i,\rho(i)}-C(\lambda_i+\lambda_{\rho(i)})
=D_{i,\rho^{-1}(i)}-C(\lambda_i+\lambda_{\rho^{-1}(i)}).
```

Thus the adjusted secant is the same constant B_Y on every edge of this cycle. Multiplying by the lambda difference and telescoping along the cycle shows that for some A_Y,

```math
a_i=A_Y+B_Y\lambda_i+C\lambda_i^2\qquad(i\in Y_1).
```

The constant and linear coefficient could vary across different cycles, but this one cycle suffices. The common row equation for every v in X_0 also gives

```math
a_v=B_X\lambda_v+C\lambda_v^2,\qquad B_X=2\kappa/k\ne0.
```

There is no constant term on X_0. These are identities in the exact rational function field.

## 3. Reverse matching and the average-resolvent contradiction

Fix any omitted i in Y_1. By hypothesis (automatic for X_0=X), a normalized matching sigma preserving X_0 on the opposite side exists. The quadratic formula on X_0 gives D_vh=B_X+C(lambda_v+lambda_h); hence M_sigma=C L_sigma. The reverse row equation gives

```math
(\theta_i-C)L_\sigma=\frac{2\kappa}{\lambda_i}p.
```

In particular theta_i-C is nonzero, and L_sigma is a nonzero scalar multiple of p. The parity-walk reasoning again implies that every cycle of sigma has length four with opposite sites of opposite p sign. The earlier cycle balance also gives sum_{v in each cycle} p_v lambda_v=0.

Define the neighbor lambda sums

```math
N_Y(i)=\lambda_{\rho(i)}+\lambda_{\rho^{-1}(i)},\qquad
N_X(v)=\lambda_{\sigma(v)}+\lambda_{\sigma^{-1}(v)}
```

and put F=(E+E')/2. These sums are unaffected by whether a normalized permutation was inverted from its original old-to-new orientation.

We compute F_vi in two independent ways using the line-intersection formula. In the card omitting v, the two points for site i have abscissae r_i,r'_i equal to its intersections with its predecessor and successor lines. If the full a's on that cycle have the quadratic form a=A+B lambda+C lambda^2, then their secants are D_ij=B+C(lambda_i+lambda_j). Averaging the two intersection abscissae yields

```math
a_v\frac{r_i+r'_i}{2}
=\frac{\lambda_v}{4}
\big[(\theta_v-C)(2\lambda_i+N_Y(i))-2B\big].
```

But F_vi=a_v(lambda_i/lambda_v-(r_i+r'_i)/2). Inserting a_v=B_X lambda_v+C lambda_v^2 and B=B_Y gives

```math
F_{vi}
=C\lambda_v\lambda_i+\frac{B_Y\lambda_v}{2}
+\frac{B_X}{4}(2\lambda_i-N_Y(i)).
```

Now compute F_iv using the opposite card omitting i. The sites v in X_0 have quadratic formula B_X lambda_v+C lambda_v^2. Put D_i=lambda_i(theta_i-C), nonzero by the reverse equation. The same derivation gives

```math
F_{iv}
=C\lambda_i\lambda_v+\frac{B_X\lambda_i}{2}
+\frac{D_i}{4}(2\lambda_v-N_X(v)).
```

Symmetry of F forces these expressions to coincide, so after cancellation

```math
D_i N_X(v)=2(D_i-B_Y)\lambda_v+B_X N_Y(i)
\qquad(v\in X_0).
```

Within any four-cycle of sigma two opposite sites v,h have exactly the same two neighbors, hence N_X(v)=N_X(h). Their lambda values are distinct, so subtracting forces D_i=B_Y. Since D_i is nonzero, the displayed equation now says N_X(v) is a constant independent of v.

This is impossible on any four-cycle of sigma. Write its consecutive lambda values as x_1,x_2,x_3,x_4. Equal neighbor sums mean x_1+x_3=x_2+x_4. The cycle-wise signed lambda balance and opposite signs at opposite sites mean that either x_1+x_2=x_3+x_4 or x_1+x_4=x_2+x_3 (up to overall sign). Each combined with the opposite-pair sum equality forces two of the x's to coincide. This contradicts distinct full b. The common normalized matching is therefore impossible.

The argument does not use equal diagonal a's at different vertices, constant degrees or a graph-order bound. It does require invariant difference range (to get the same nonzero scalar kappa times constant signed factors on the two sides).

## 4. Isolated degree bands of four active sites are impossible

Apply the degree-level restrictions from RANK-TWO-LINE-INTERSECTION-CYCLES. Each full degree occurs equally often among q-positive and q-negative sites. A matching cannot jump over a missing degree level. Let Y_0 be a connected component of the support's full degree levels (consecutive levels, with at least one missing intervening degree to the next band). If Y_0 has exactly four vertices, there are two possibilities.

- One full degree, two + and two - signs. The previous isolated-level injection already forbids the switch: two possible alternating four-cycles and at least four omitted sites in X.
- Two adjacent full degrees, one + and one - site at each. Denote these L+,L-,H+,H- with H=L+1. For omitted p-positive v, the old card degrees on L+,L-,H+,H- are respectively L,L-1,L+1,L, and the new card degrees are L-1,L,L,L+1. Thus the matching must take L- to L+ and H+ to H-. Of the two remaining bijections, one makes two-cycles, impossible. The unique permitted permutation is L- -> L+ -> H+ -> H- -> L-. For p-negative v the same degree matching condition is reversed, so the unique permitted permutation is its inverse. After normalization, all v in X therefore use the identical permutation on Y_0. The common-matching impossibility just proved gives a contradiction.

A band of two vertices is also impossible from the no-one/no-two-cycle rule. Therefore **every nonempty consecutive full-degree band within either active support must contain at least six vertices**, without restricting graph order or the total sizes of the supports. In particular each full support has at least six sites, improving the previous at-least-four bound in the invariant distinct-response setting. Every rank-two ambiguity of this kind must be supported within a projective response class of size at least twelve.

Combining with ordinary rank-three exclusion, if dim K<=3 and each projective response class C has dim(K intersect coordinate-C)<=2 and contains fewer than twelve vertices, all possible adjacency differences are excluded. Indeed ranks one and three are impossible, and rank two localizes its whole invariant cyclic subspace to one class. The dimension-at-most-two condition there forces the rank-two range itself invariant, so the new support-band condition applies. The same proof excludes rank two independently of total K dimension under that local condition, but does not control ranks four and higher. These are sufficient structural criteria, not a numerical-order reconstruction result.

## 5. Prior art and audit

[ProofAtlas, graph reconstruction working record, August 2026](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) explicitly reports common-target card permutations, cyclic splitting, and open audit-sensitive steps in its earlier checkerboard route. The underlying full equations were not accessible; the precise overlap with our common-*paired-fingerprint*-permutation obstruction (which is not a full card isomorphism) is uncertain. Credit the earlier route and do not claim novelty of cyclic splitting. [Fan–Du–Dong 2012](https://arxiv.org/pdf/1207.6765) and [Godsil–McKay 1982](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf) provide prior low-rank and switching structure. The particular argument explored here derives quadratic full fingerprint relations from repeated normalized line-intersection matchings and uses the same symmetric average entry from opposite actual deletions to rule them out. Bounded targeted searches found no verified exact earlier proof, but priority remains uncertain. General Kelly–Ulam is open.

Audit: normalizing by inverse reverses L,M and cancels the sign of the omitted vertex; it leaves predecessor-plus-successor sums unchanged. The same normalized permutation at two distinct omitted lambda values cannot have equal theta values. Subtraction gives common C and polynomial a on one four-cycle, without assuming the same B_Y on all cycles. The reverse permutation is not assumed constant; its exact equation follows because a on X_0 has a common quadratic coefficient. Nonzero denominators follow from distinct lambda and nonzero kappa and theta_i-C. The average F expressions are obtained by averaging the actual two abscissae, not by averaging unmatched local data. They use the same full F_vi=F_iv, and opposite vertices of any four-cycle share the same neighbor sum, forcing a constant neighbor sum that contradicts the cycle signed balance. The restricted X_0 variant explicitly requires reverse matching on X_0; no arbitrary restriction of a permutation is used. The four-site degree band analysis lists both multiplicity possibilities, avoids crossing missing levels, checks the forbidden two-cycles, and uses normalized orientation for p-negative. The implication to corank three relies on the independently derived ordinary rank-three exclusion and local dimension condition, not global K invariance. Keep on research pending consolidation and independent review.
