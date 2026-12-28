# Coupled six-site core is impossible at ordinary walk corank three

**28 December 2026. Partial research on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** This closes the six-site coupled-side case under globally distinct full response columns, using the cross-side square identity and a visible second cyclic module. It leaves only the eight-site coupled side (two four-cycles) in this distinct-response corank-three branch. Unrestricted reconstruction and repeated-response cases remain open. Direct self-audit only, no independent review or formal verification.

## 1. Hypotheses and simultaneous exterior partners

Use the setting and notation of [CORANK-THREE-COUPLED-FINITE-CORE.md](CORANK-THREE-COUPLED-FINITE-CORE.md), [COUPLED-CYCLE-CONSTANT-RELATIONS.md](COUPLED-CYCLE-CONSTANT-RELATIONS.md) and [COUPLED-CROSS-SIDE-SQUARE-IDENTITY.md](COUPLED-CROSS-SIDE-SQUARE-IDENTITY.md). In particular K=span(p,w,q) of dimension three, L_p=span(p,w) and L_q=span(q) have disjoint coordinate supports, p,w are orthogonal of equal norms, the full rational resolvent difference is T=fq^T+qf^T with

```math
f=\kappa[(\xi-d)p+c w],\quad c\ne0,\quad
A p=a p+c w-\tfrac12||p||^2q,\quad A w=c p+d w .
```

Here xi is the spectral variable. Let X=supp(p), X_*=supp(p) union supp(w), Z=X_* minus X, and Y=supp(q). Suppose |X_*|=6; then |X|=4, |Z|=2, and Y consists of four signed sites A=L-, B=L+, C=H+, D=H- at exactly two adjacent degrees. The epsilon_i sign is +1 for low and -1 for high, and q_i is the signed site sign. Write z for the indicator vector of Z (not the spectral variable).

For every omitted i in Y the actual card permutation on X_* has precisely two three-cycles, by the cross-side square theorem. Each triple has two opposite signed p sites and one r-only Z site; all three have equal full degree. On the other surviving coordinates the permutation is an involution tau, fixing the one surviving Y site with ratio q/epsilon equal to q_i/epsilon_i, and pairing the other low/high Y sites respectively to two distinct genuine exterior vertices. Let U be the permutation matrix on X_*, J=U-U^T and N=range J, the direct sum of the two triple sum-zero planes. Put l=q_i/epsilon_i. The earlier proof gives -J z=l p, z_N=l J p/3, and the exterior partner adjacency columns projected onto N are +z_N for the low partner, -z_N for the high one. Every other exterior column has zero N projection.

A binary column whose N projection equals +z_N has, within each triple, value 1 on its r-only site and 0 on both signed sites. Indeed projection subtracts the triple mean and requires the difference from the signed sites to the r-only site to be exactly one. Thus the low partner has adjacency column exactly z on all six sites. Likewise the high partner has column precisely 1_{X_*}-z. Call these vertices alpha,beta respectively.

These two vertices are the **same for every reverse deletion**, even if the triple partitions vary. A column equal to z has nonzero N projection +z_N for every eligible partition (each triple has exactly one Z site); a column equal to 1-z has projection -z_N for every partition. In any one card each of these nonzero projection types occurs at exactly one exterior vertex. All exterior vertices remain present for all omitted i in Y, so these two identified types guarantee common, unique partners alpha,beta.

Define a constant balanced vector s supported on Y union {alpha,beta} by

```math
s_j=-\epsilon_j/2\ (j\in Y),\qquad s_{\alpha}=1,\quad s_{\beta}=-1 .
```

Its full response lambda_s=1^T E s is nonzero: otherwise s belongs to K, whereas K is supported entirely on X_* union Y and s has nonzero coefficients at two genuine exterior vertices. This is true without any assumptions on how the remaining collar vertices connect to each other.

## 2. Visible cyclic module and rational response equations

Fix any one omitted i in Y, with its U,J,N and l as above. Write lambda_j=b_j=1^TE e_j, a_j=E_jj, E=(xi I-A)^(-1), and lambda for the full column E1. N contains L_p by the saturated skew-rank argument. Its orthogonal complement to L_p inside N is H=J L_p: on N, J²=-3I, and the reflection negating L_p anticommutes with J by Q_p U Q_p=U^T. Therefore J sends L_p into its orthogonal complement and is invertible on N, proving the equality of the two-dimensional spaces. The symmetric unchanged induced adjacency A_*=A_{X_*} commutes with U and J, and preserves L_p, H and N.

The entire cross adjacency into H is rank one with column factors z_N and s. In fact z_N belongs to H since z_N=l Jp/3. From the full Y row formula r_j=1_{X_*}/2-epsilon_j z/2-q_j p/2, the H projection is -epsilon_j z_N/2. For alpha,beta it is respectively +z_N,-z_N, and every other exterior vertex has zero N projection. Hence, for any vector x outside X_*, the H projection of its adjacency contribution is z_N s^T x. This formula includes the full four Y sites, not merely the surviving three.

Let lambda_N be projection of lambda restricted to X_* onto N. It belongs to H because lambda is orthogonal to K. Let F=(E+E')/2, with A' the deck mate adjacency; put F_i=(F_{X_*,i})_N. This is in H because the rank-two switch changes the cross resolvent by q_i f and conjugation by the reflection negating L_p flips the L_p part: the L_p projection of E_{X_*,i} is -q_i f/2. Thus F_i also equals the H projection of E_{X_*,i}. Both 1 and the coordinate e_i have zero H projection (H consists of balanced vectors on X_* and i lies outside X_*). Project their two full resolvent equations onto H. Using the cross adjacency description gives

```math
(\xi I-A_*)\lambda_N=z_N\lambda_s,
\qquad
(\xi I-A_*)F_i=z_N E_{s,i},
\qquad E_{s,i}=s^T E e_i .
```

Here the matrix xi I-A_* acts on the invariant space H. Its rational inverse exists.

The full-to-card deletion formula gives the actual old/new card ones response on X_* as lambda_{X_*}-(lambda_i/a_i)E_{X_*,i} and its primed version. Let k_i=lambda_i/a_i, nonzero. Because U is part of a genuine old-to-new card permutation and preserves N, their projections satisfy

```math
U(\lambda_N-k_i F_i+k_i q_i f/2)
=\lambda_N-k_i F_i-k_i q_i f/2 .
```

On N, U=(J-I)/2 and J²=-3I, so U-I is invertible there and (U-I)^(-1)(U+I)=-J/3. Rearranging gives

```math
\lambda_N-k_i F_i=\frac{k_i q_i}{6}J f .
```

The restriction of A_* to L_p obeys A_*p=a p+c w, A_*w=c p+d w. Consequently

```math
(\xi I-A_*) f=\kappa L(\xi)p,
\qquad L(\xi)=(\xi-a)(\xi-d)-c^2 .
```

Since J commutes with A_* and Jp=3l z_N, applying xi I-A_* to the preceding response identity and using q_i l=epsilon_i gives

```math
z_N(\lambda_s-k_i E_{s,i})
=\frac{k_i\epsilon_i}{2}\kappa L(\xi)z_N .
```

As z_N is nonzero,

```math
\boxed{E_{s,i}=\frac{a_i}{\lambda_i}\lambda_s
-\frac{\epsilon_i}{2}\kappa L(\xi).}
```

This equality holds for every i in Y, even if their permutation decompositions on X_* are different: s is common to all four cards by section 1, and all other coefficients are full graph quantities.

## 3. The signed-line quadratic has zero constant coefficient

Multiply the boxed equality by q_i and sum over Y. Since E q is in K, and s is orthogonal to p,w by disjoint support and to q since sum epsilon_i q_i=0, the left side sums to zero. The last displayed term also sums to zero by the same sign balance. Hence

```math
\lambda_s\sum_{i\in Y}\frac{q_i a_i}{\lambda_i}=0.
```

As established in the finite-core proof, the common normalized matching on Y for omissions in X gives a quadratic fingerprint relation

```math
a_i=A_0+B_0\lambda_i+C_0\lambda_i^2\quad(i\in Y),
\qquad C_0=-\xi+O(1).
```

The q sum and q-weighted lambda sum vanish. Substituting into the signed sum above yields lambda_s A_0 sum q_i/lambda_i=0. The reciprocal sum is nonzero: the two positive lambda values and two negative lambda values have equal sum, whose leading term is 2/xi. If their reciprocal sums also agreed, their two products would agree; their unordered pairs would then coincide as roots of the same monic quadratic, contrary to distinct full response columns. Since lambda_s is nonzero by the support argument, necessarily

```math
A_0=0,\qquad
\theta_i:=a_i/\lambda_i^2=C_0+B_0/\lambda_i\quad(i\in Y).
```

Also B_0=2+O(xi^(-1)): from a_i/lambda_i=1+O(xi^(-1)) and C_0 lambda_i=-1+O(xi^(-1)), use B_0=a_i/lambda_i-C_0 lambda_i. In particular B_0 is nonzero.

## 4. No two omitted sites can use the same triple partition

For a reverse card omitting i in Y, normalize its matching permutation on X_* by inversion if q_i=-1, and keep it if q_i=+1. This is its actual permutation U or inverse, because no migrations outside X_* occur. Let rho denote that normalized permutation and define the rational vector

```math
\mathcal L_v=\lambda_{\rho(v)}-\lambda_{\rho^{-1}(v)},\qquad
\mathcal M_v=D_{v,\rho(v)}-D_{v,\rho^{-1}(v)},
\quad D_{v,h}=(a_v-a_h)/(\lambda_v-\lambda_h).
```

The exact paired-line equation on the coupled side is

```math
\theta_i\mathcal L-\mathcal M=2 f/\lambda_i.
```

Every triple has constant full degree by the cross-side theorem. Hence each coordinate of mathcal L is O(xi^(-3)), since the full responses of both cyclic neighbors start at 1/xi with the same degree as their xi^(-2) coefficient.

The orientation of each normalized triple is determined by its partition and the omitted degree sign epsilon_i. Indeed J z=-l p=-q_i epsilon_i p for the old-to-new actual U, so the skew of the normalized permutation maps z to -epsilon_i p. On a specified triple (one Z site, two opposite p sites), precisely one of its two orientations has this skew action. Thus if two omitted sites i,j use the same unordered triple partition, their normalized permutations are identical for epsilon_i=epsilon_j, and inverse for epsilon_i=-epsilon_j.

If their degree signs agree, the shared mathcal L,mathcal M give by subtraction

```math
(\theta_i-\theta_j)\mathcal L
=2(1/\lambda_i-1/\lambda_j)f .
```

The reciprocal difference is nonzero. The zero-constant relation from section 3 gives theta_i-theta_j=B_0(1/lambda_i-1/lambda_j), so B_0 mathcal L=2 f. This is impossible: B_0 has finite nonzero limit two, mathcal L=O(xi^(-3)), while f has nonzero leading term p/xi².

If their degree signs differ, invert the normalized permutation in the second equation, negating both mathcal L and mathcal M. Subtract with this sign included:

```math
(\theta_i-\theta_j)\mathcal L
=2(1/\lambda_i+1/\lambda_j)f.
```

Now theta_i-theta_j=O(1) from theta_h=xi-2 deg(h)+O(xi^(-1)), and the left side is O(xi^(-3)). But the right side has nonzero leading coefficient 4p/xi. Contradiction again. Thus every one of the four omitted sites requires a different unordered triple partition.

## 5. There are at most two such partitions

The constant-cycle theorem applies because every reverse card has two three-cycles. Its exact coefficient dichotomy for c w gives one of two forms, with both Z entries opposite +/-1.

- If c²=3/4, the four p-site coefficients c w are +/-1/2, with the two on the same triple equal and of sign opposite to that triple's r-only entry. The two sites of each coefficient sign must therefore be grouped with the fixed opposite-sign Z site; the triple partition is uniquely determined by the full coefficients.
- If c²=1, the four p-site coefficients consist of one +1, one -1 and two zeros. Each r-only site must be grouped with the p-site coefficient opposite to it and one zero coefficient, by triple balance and the prior explicit dichotomy. There are at most two assignments of the two zero sites to the two fixed Z sites. The p signs constraint can only remove assignments.

Thus in either case at most two unordered triple partitions are available across the four reverse deletions. Section 4 requires four distinct partitions. This contradiction excludes the six-site coupled-side branch for ordinary walk corank three with distinct full response columns.

Together with the earlier invariant exclusion and full signed-line reduction, the only remaining distinct-response branch has |Y|=4, |X_*|=8, two actual four-cycles on the coupled side in every reverse card, with the exact three-exterior-partner restrictions of the cross-side square theorem. There is no bound on full graph order, and repeated full response columns still need separate treatment.

## Prior art and self-audit

The [ProofAtlas August 2026 graph reconstruction working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) explicitly records the one-sided coupled finite-core bridge as an unresolved audit-sensitive task, and its earlier cyclic-splitting, multiplicity, and reflection-rank approaches are credited. The retained proof is unavailable; exact priority of this closure is not asserted. The direct current literature and formalization screens from the accompanying cross-side square note found no accepted resolution of general Kelly–Ulam; [Farrugia](https://arxiv.org/abs/2612.33579) and [Zhu–Yue](https://arxiv.org/abs/2609.36895) concern corank-two walk-matrix equivalence rather than this deck result.

Audit: the low/high partner columns must be exactly z and 1-z as binary vectors because their projections subtract each triple mean, and uniqueness across arbitrary triple partitions follows from exactly one occurrence of each type in every reverse card. This makes s independent of the chosen omitted site. s cannot be invisible because its two genuine exterior coordinates are outside the complete support of K. J L_p equals H by anticommutation of J with the reflection and invertibility on nonreal N, not by generic spectral assumptions. The induced adjacency commutes with U because this is an actual card permutation preserving the unchanged X_* graph. The full cross adjacency into H includes the omitted i's row, and its signs are exact. Resolvent response projection on H uses zero right-hand side, since both ones and the omitted external basis vector are orthogonal to H. The L_p component of E_{X_*,i} is -q_i f/2 by conjugation, so F gives exactly the visible projection. Card local response equality applies to the genuine U. The inverse identity (U-I)^(-1)(U+I)=-J/3 follows from J²=-3I. After applying xi I-A_* the factor q_i l equals epsilon_i. Summing the boxed identity against q uses s orthogonal to K (its p,w,q inner products zero) even though s itself is not in K. The reciprocal signed sum nonzero proof uses distinct four lambda and nonzero common pair sum. The old/new permutation inversion depends on q, and its skew action on z determines each normalized triple orientation from epsilon. Subtraction of the row equations is valid for identical permutations, and inversion negates both line-difference vectors. The orders at infinity follow from full degree equality on each triple and the nonzero leading p coefficient. The finite partition count uses exact prior coefficient constraints, no graph-order enumeration. These are self-audits, not independent review; the general conjecture remains open.
