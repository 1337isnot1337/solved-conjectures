# Paired-card line-intersection cycles constrain rank-two switches

**28 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Extends [RANK-TWO-PROJECTIVE-LOCALIZATION.md](RANK-TWO-PROJECTIVE-LOCALIZATION.md) and [RANK-TWO-PAIRED-PRODUCT-OBSTRUCTION.md](RANK-TWO-PAIRED-PRODUCT-OBSTRUCTION.md). The earlier all-corank cyclic splitting and checkerboard card-permutation route is credited to ProofAtlas. Self-audited, independent review and formal verification absent; general conjecture open.

## 1. A general exact line-intersection matching rule

Use the complete persistent colored deck and full response columns b_i distinct within each color. Suppose a rank-two adjacency difference is possible between two aligned candidates. The full resolvent difference T=E'-E has disjoint rational factors T=fg^T+gf^T with supports X,Y, localized to a single projective response class. Write b_i=lambda_i b_* for those sites and let a_i=E_ii=E'_ii.

Fix an omitted vertex v in X. Cancel all unchanged local fingerprint occurrences away from Y in the two matched v-card paired multisets. On Y write s_i=lambda_i/lambda_v, t_i=E_vi/a_v, t'_i=E'_vi/a_v, delta_i=t'_i-t_i=f_v g_i/a_v. In the card coordinates r=s_i-t_i and w=d_i/a_v+r^2, the full site i always lies on the affine line

```math
\ell_i:\quad w=2s_i r+a_i/a_v-s_i^2 .
```

Indeed w=a_i/a_v+s_i^2-2s_i t_i. Since b_i distinct, the line slopes 2s_i are all distinct. The old and new points on each line are distinct because delta_i is nonzero on the switch rectangle.

The old and new point multisets on Y are equal, so choose a bijection pi_v of the sites pairing each old point of i with the new point of pi_v(i). This is a multiset matching, **not necessarily an isomorphism of the actual cards**. It can have neither a fixed point nor a two-cycle. A fixed point would identify the distinct old and new point on that line. A two-cycle would require the two distinct points on each of two nonparallel lines to be their unique intersection.

Write r_ij for the abscissa of the intersection of lines i,j. Then

```math
r_{ij}=\frac{s_i+s_j}{2}-\frac{a_i-a_j}{2a_v(s_i-s_j)},
\qquad
\delta_i=r_{i,\pi_v(i)}-r_{i,\pi_v^{-1}(i)} .
```

Define theta_v=a_v/lambda_v^2 and D_ij=(a_i-a_j)/(lambda_i-lambda_j). Multiplying the abscissa identity by 2a_v/lambda_v gives the exact full-site equation

```math
\frac{2f_v}{\lambda_v}g_i=
\theta_v(\lambda_{\pi_v(i)}-\lambda_{\pi_v^{-1}(i)})
-(D_{i,\pi_v(i)}-D_{i,\pi_v^{-1}(i)}).
```

It holds for each i in Y. Every term except the resolvent factor f_v g_i is from the full fingerprint inventory and the permutation of actual paired points. Degenerate concurrent line intersections do not affect the statement; existence of some bijection follows from true multiset equality, and a fixed point or two-cycle is still impossible.

For each individual cycle C of pi_v, multiset equality restricted to that cycle holds. The first-coordinate differences and the second-coordinate differences w_i-w'_i=2s_i delta_i therefore give

```math
\sum_{i\in C}g_i=0,\qquad \sum_{i\in C}g_i\lambda_i=0.
```

These are cycle-wise, not merely whole-support, balances. In particular the field vector g restricted to C gives a relation among the full response columns; if g is constant, that relation is a constant-coordinate member of K.

## 2. Invariant signed switches: repeated permutation dichotomy

Assume now that range(A'-A) is A-invariant. Then T=kappa(pq^T+qp^T) with p,q constant signed vectors of disjoint support, having entries +/-1 there and sign-balanced in each color. We use X=support(p),Y=support(q), f_v=kappa p_v,g_i=q_i. This case is automatic when dim(K intersect coordinate-C)<=2. Both supports have at least four vertices under distinct full b, as in the earlier localization.

Every cycle of pi_v has equally many positive and negative q signs by the cycle balance. It must therefore have even length at least four. If a signed support is minimal for a nonzero constant response relation inside Y, pi_v is necessarily one single cycle: otherwise restricting q to one of multiple cycles gives a smaller nonzero relation.

Let L_pi be the vector with entries lambda_pi(i)-lambda_pi^(-1)(i), and M_pi the vector D_i,pi(i)-D_i,pi^(-1)(i), on Y (or on any union of cycles under consideration). The line equation reads

```math
\theta_v L_{\pi_v}-M_{\pi_v}
=\frac{2\kappa p_v}{\lambda_v}q .
```

If two distinct omitted vertices v,h in X admit the same matching permutation on that set, necessarily theta_v!=theta_h. Otherwise their right sides are equal, which requires p_v/lambda_v=p_h/lambda_h. The full b distinctness gives distinct lambda for same sign; opposite signs cannot have equal quotients because at a sufficiently large common-diagonal real specialization all lambda have the same nonzero sign (choose the reference direction b_* to be one of the full responses in the class). Thus theta differs.

Subtracting the equations shows L_pi is a scalar multiple of q. This scalar is nonzero: if L_pi=0 on a cycle, lambda_next=lambda_prev, which would force a two-cycle since all lambda distinct. The right-side scalar difference is likewise nonzero by the same sign/distinctness argument. Hence M_pi is also proportional to q. Conversely these proportionalities are only necessary for repeated matching, not a sufficiency claim.

When L_pi=k q for nonzero k, each cycle of pi must have length four. To see this, take an even cycle i_0,...,i_{2m-1}; the equation says lambda_{i_{j+1}}-lambda_{i_{j-1}}=k q_{i_j}. The two parity subsequences of lambda along that cycle are closed walks with steps exactly +k or -k and distinct sites until returning. Divide by k and subtract the starting value. Each is an integer-valued closed walk with unit steps. If it has more than two steps, its maximal visited integer has equal preceding and following integers (one less), contradicting that its pre-return sites were distinct. Thus each parity sequence has length two and the original cycle length is four. Its opposite sites have opposite q signs by summing the steps on each parity sequence; the cyclic signs are two adjacent pluses and two adjacent minuses, up to cyclic rotation and reversal.

This proof uses exact rational identities, not a numerical spacing test.

## 3. Restrictions from full degree levels

Under the chosen invariant signed switch the full degrees d_i are equal in both candidates at corresponding vertices and known. Across X,Y the old adjacency is (1-p_v q_i)/2, new adjacency (1+p_v q_i)/2. Equality of card degrees on matched old site i and new site pi_v(i) gives

```math
d_i-d_{\pi_v(i)}=-\frac{p_v}{2}(q_i+q_{\pi_v(i)}).
```

Thus every cycle moves only within a consecutive-degree band in Y: it cannot cross a missing full degree in the support. Also the histogram equality of the old and new degrees of Y (canceling unchanged sites) shows sign balance separately at every full degree. For example when p_v=+1, let h_k=#positive q at full degree k minus #negative q at that degree. Equality of local degree multiplicities at k gives h_k=h_{k+1}; finite support forces every h_k=0. Reverse sign gives the same equation.

For a repeated permutation the previous four-cycle condition, combined with the degree transition rule, shows each of its cycles occupies two consecutive degrees, each containing exactly one positive and one negative signed site. Indeed the two equal-sign adjacent edges change degree by one in opposite directions; the other two edges leave degree unchanged. This is a necessary exceptional configuration for any repetition of a paired-point matching.

In particular, if a set Y_0 of Y consists of a full degree level isolated from both adjacent degrees within Y, every matching restricts to a permutation of Y_0. It must alternate q signs along all its cycles, by the degree equation. No such permutation can be repeated for two distinct omitted vertices of X: the repeated-permutation condition requires opposite signs at opposite sites of four-cycles, while an alternating-sign four-cycle has the **same** sign at opposite sites. Equivalently, in a balance on a parity subsequence the sum of the constant nonzero k q_i cannot vanish. This argument uses only equations on Y_0, regardless of how the other sites are matched.

Write |Y_0|=2m (the signs are balanced by full degree). A permutation alternating signs is a bijection from plus sites to minus sites and one back. Excluding every two-cycle means their composition on the plus sites is a derangement. Thus the number of allowed choices is m! times the derangement number !m. Choose a paired-point matching for each omitted vertex v in X. The restriction to Y_0 is injective in v, so

```math
|X|\le m!\,!m .
```

In particular an isolated degree level in Y consisting of two active sites is impossible (no such permutation), and an isolated level consisting of exactly four active sites is impossible (m=2 yields only two choices, whereas |X|>=4). The same holds with X and Y reversed. This is a structural certificate for arbitrarily large graphs and arbitrarily large total switch supports: it applies when even a subset forms an isolated degree level. No claim that every support contains such a level.

## 4. Prior art and audit

The [ProofAtlas August 2026 graph reconstruction record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) already reports the rank-two checkerboard route, exceptional migrations and common-target card permutations, with unresolved finite-core tasks. Its full equations were not accessible in this bounded comparison; preserve attribution and uncertainty. [Fan–Du–Dong 2012](https://arxiv.org/pdf/1207.6765) classifies low-rank signed graphs, [Godsil–McKay 1982](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf) is classical switching, and [Barrus 2012](https://doi.org/10.1016/j.disc.2012.04.014) treats degree-preserving two-switches and isomorphism. The particular contribution investigated here is the exact line-intersection formula from the **paired rational card response and diagonal** data, cycle-wise response balance, and the repeated-permutation/isolated-level exclusion. Bounded searches found no exact match for this algebraic criterion; priority uncertain. General reconstruction remains open.

Audit: paired-card cancellation removes equal whole occurrences, not an assumed surviving graph isomorphism. Distinct lambda ensures distinct line slopes and denominators; nonzero rank-two cross entries force old/new points distinct. For a cycle, r and w differences both telescope because the matching permutes the same cycle's endpoints. In the invariant signed case f_v=kappa p_v, so no residue dependence on v is overlooked. For repeated matchings, distinct lambda and common sign at large z forbid equal signed reciprocal quotients, and the argument applies even on a restricted union of cycles. The integer parity-walk proof works because all rational lambda functions are distinct and division by nonzero k converts each step to exactly +/-1. Degree transitions use actual binary original/switched adjacency and equality of the local pair's degree, obtained from its resolvent expansion. Histogram sign balance requires cancellation of unchanged Y-exterior contributions and holds separately from the spectral response balance. The counting formula excludes two-cycles by derangements of the composed plus permutation; cycles of larger length are not forbidden. No assertion of matching all card adjacency relations is made. Unresolved general cases include noninvariant U, larger consecutive degree bands, and the exceptional four-cycle repetition. Keep on research pending independent review.
