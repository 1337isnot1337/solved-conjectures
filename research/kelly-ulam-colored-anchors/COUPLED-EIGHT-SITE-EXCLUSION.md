# Eight-site coupled core exclusion and the distinct-response corank-three theorem

**28 December 2026. Partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** This excludes the last possible coupled core when the ordinary walk matrix has corank three and pairwise distinct rows. Together with the previous branch exclusions, it proves ordinary deck reconstruction for all graphs with that corank and distinct rows, independently of graph order or any full adjacency spectral simplicity assumption. Repeated walk rows at corank three and the general conjecture remain open. This is self-audited mathematics, not an independent review, formalization or priority claim.

## 1. Reduction and notation

Suppose two nonisomorphic finite simple graphs with the same ordinary vertex deck have common ordinary invisible space K of dimension three, aligned by actual matched deleted-card occurrences. Assume all full ones-response functions lambda_j=1^T E e_j are pairwise distinct, with E=(xi I-A)^(-1), xi the spectral variable. Put a_j=E_jj, theta_j=a_j/lambda_j², F=(E+E')/2, and write g_j for the full vertex degree.

By the earlier [rank-three exclusion](ORDINARY-RANK-THREE-EXCLUSION.md), [invariant-switch exclusion](CORANK-THREE-INVARIANT-SWITCH-EXCLUSION.md), [cyclic split](RANK-TWO-CYCLIC-SPLIT.md), [signed-line reduction](CORANK-THREE-COUPLED-LINE-REDUCTION.md), [finite-core theorem](CORANK-THREE-COUPLED-FINITE-CORE.md), [cross-side square identity](COUPLED-CROSS-SIDE-SQUARE-IDENTITY.md), and [six-site exclusion](COUPLED-SIX-SITE-EXCLUSION.md), the only remaining case has

```math
K=L_p\mathbin\oplus L_q,\quad
L_p=\operatorname{span}(p,w),\quad L_q=\operatorname{span}(q),
\quad\Delta=pq^T+qp^T,
\quad E'-E=fq^T+qf^T.
```

The disjoint signed factors p,q are balanced, p perpendicular to w, ||p||=||w||. Write X=supp(p), X_*=supp(p) union supp(w), Z=X_* minus X, Y=supp(q). Here |X_*|=8 and |Y|=4, the latter with q signs -,+,+,- in the order L-,L+,H+,H- (H=L+1). The coupled factor is

```math
f=\kappa[(\xi-d)p+c w],\qquad
L(\xi)=(\xi-a)(\xi-d)-c^2,\qquad c\ne0 ,
```

where kappa has leading term xi^(-3). With A_*=A_{X_*} the unchanged induced adjacency, A_*p=a p+c w, A_*w=c p+d w.

Every actual reverse card isomorphism (omit i in Y) preserves X_* and has a permutation U on X_* consisting of two four-cycles; all exterior survivor cycles are involutions. Its reflection Q_p on L_p reverses U, Q_p U Q_p=U^T, and the nonreal space N=range(U-U^T) contains L_p. On N, U²=-I and N is the opposite-coordinate antisymmetric subspace on the two cycles. In particular p,w take opposite values at opposite positions, and Z is a union of opposite pairs. Each reverse isomorphism pairs each of the three surviving Y sites to a distinct exterior vertex, as established in the cross-side square identity. The full graph can have arbitrarily many other vertices.

## 2. Every reverse line-difference vector is proportional to f

Fix one reverse omission i and any of its genuine U. The complementary space H=U L_p inside N is orthogonal to L_p (because Q_p U Q_p=-U on N), has dimension two, and N=L_p direct sum H. A_* commutes with U and preserves both spaces because U is an automorphism of its induced graph. The full response lambda=E1 has projection lambda_N in H.

Define a constant exterior vector h_i supported on the three partners of the surviving Y sites, taking the value q_i q_j at the partner of j. Thus its values are two -1 and one +1 and its coordinate sum is -1. By the established cross-side square identity the projected exterior adjacency columns into H are -q_j U p/2 at those partner sites, and zero at other genuine exterior sites. The four full Y columns have projection zero onto H. In terms of u_i=q_i U p the entire cross adjacency into H is therefore -u_i h_i^T/2.

Project (xi I-A)lambda=1 onto H. Ones project to zero there, giving

```math
(\xi I-A_*)\lambda_N=-\tfrac12 q_i U p\,\lambda_{h_i},
\qquad \lambda_{h_i}=1^T E h_i .
```

The inverse of xi I-A_* on p is ((xi-d)p+c w)/L(xi)=f/(kappa L(xi)). Since A_* commutes with U,

```math
\lambda_N=-\frac{q_i\lambda_{h_i}}{2\kappa L(\xi)},U f .
```

Normalize the reverse permutation by inversion if q_i=-1. For any cycle define its rational successor-minus-predecessor vector and analogous secant difference vector by

```math
\mathcal L_v=\lambda_{\rho(v)}-\lambda_{\rho^{-1}(v)},\qquad
\mathcal M_v=D_{v,\rho(v)}-D_{v,\rho^{-1}(v)},\qquad
D_{v,h}=(a_v-a_h)/(\lambda_v-\lambda_h).
```

With U the old-to-new permutation matrix, mathcal L=-q_i(U-U^T)lambda=-2 q_i U lambda_N. Since U²=-I on f in N, the previous formula yields exactly

```math
\mathcal L=-\frac{\lambda_{h_i}}{\kappa L(\xi)}f
=\frac{2}{B_i} f,
\qquad
B_i=-\frac{2\kappa L(\xi)}{\lambda_{h_i}}.
```

The scalar is well-defined and has B_i=2+O(xi^(-1)): lambda_{h_i}=-1/xi+O(xi^(-2)), and kappa L=1/xi+O(xi^(-2)). No common exterior partner labels across different i are required.

The exact reverse line-intersection row equation is theta_i mathcal L-mathcal M=2 f/lambda_i. It follows that

```math
\mathcal M=C_i\mathcal L,\qquad C_i=\theta_i-B_i/\lambda_i.
```

Integrating adjusted consecutive diagonal secants around each of the two four-cycles gives a quadratic expression on that cycle C:

```math
a_v=A_C+B_C\lambda_v+C_i\lambda_v^2\qquad(v\in C).
```

The constants A_C,B_C may differ between the two cycles, and C_i and B_i may depend on the omitted i.

## 3. The opposite pairs and two-sided average-resolvent symmetry

Recall from the finite-core theorem that the common normalized forward matching on Y for every v in X is the low-high cycle rho_1 in order A=L-, B=L+, C=H+, D=H-; its mathcal L vector equals k q with k=lambda_C-lambda_A=xi^(-2)+O(xi^(-3)). On Y there are common full fingerprint coefficients

```math
a_i=A_0+B_0\lambda_i+C_0\lambda_i^2\quad(i\in Y),
\qquad C_0=-\xi+O(1).
```

In fact B_0=2+O(xi^(-1)) and A_0=O(xi^(-2)) even if A_0 is nonzero. To see this, take the diagonal secant between one high and one low Y site. Its numerator has leading order xi^(-3) (a_j=1/xi+g_j/xi³+O(xi^(-4))), and denominator order xi^(-2), so the secant is O(xi^(-1)). It equals B_0+C_0(lambda_i+lambda_j), giving B_0=2+O(xi^(-1)). Substituting any Y site into the quadratic then gives A_0=O(xi^(-2)).

Define the full forward coefficient

```math
D_v=\lambda_v(\theta_v-C_0),\qquad
a_v=C_0\lambda_v^2+D_v\lambda_v .
```

The forward row equations give D_v=2p_v f_v/k for v in X. For v in Z, the actual forward Y cycle is rho_2 or its inverse, where rho_2 is A->C->B->D->A with successor difference delta q, delta=lambda_B-lambda_A. The finite-core theorem proves delta has order xi^(-3) and all c w_v for v in Z have the same nonzero magnitude. The exact row equation D_v=2 f_v/(+delta or -delta) chooses its sign so that D_v=2+O(xi^(-1)); because f_v=kappa c w_v on Z, the sign makes **D_v identical as a rational function on all of Z**. For v in X also D_v=2+O(xi^(-1)).

Fix the same reverse omission i as in section 2. In one of its four-cycles C write its two opposite pairs as P,Q, with sums S_P=sum_{v in P}lambda_v, S_Q similarly. Because p,w have opposite values at opposite positions, an opposite pair consists either of two X sites or two Z sites; D_v is the same at its two sites (for X use p_v f_v=p_h f_h, and for Z the common D above). Call the common value D_P or D_Q. For v in P, the sum of its two reverse-cycle neighbors is S_Q. Its forward Y matching's neighbor sum at i, denoted N_Y^P(i), is also independent of which of the two sites of P is omitted: it is the sum of the two rho_1 neighbors if P consists of X sites, or the rho_2 neighbors if P consists of Z. Inverting a cycle does not change its neighbor sum.

Put t=C_0-C_i. The forward and reverse quadratic formulas for the same two opposite sites give, by subtracting and using their distinct lambda,

```math
B_C=D_P+t S_P,qquad A_C=-t\prod_{v\in P}\lambda_v .
```

Thus if t is nonzero the products of the two opposite pairs in C agree; if t=0 then A_C=0 and D_P=D_Q=B_C.

The paired-line intersection formula gives the same symmetric average entry F_{vi}=F_{iv} in two directions. When the diagonal fingerprints on the matching cycle have quadratic coefficient C and linear coefficient B, the entry for an omitted vertex v and site i equals

```math
C\lambda_v\lambda_i+\frac{B\lambda_v}{2}
+\frac{\lambda_v(\theta_v-C)}4
(2\lambda_i-\text{sum of the two neighbor lambdas at }i).
```

For completeness this is obtained by averaging the two intersection abscissae r_i and r'_i from the earlier line theorem, using D_{ij}=B+C(lambda_i+lambda_j); the constant term of the quadratic cancels. The average resolvent entry is a_v(lambda_i/lambda_v-(r_i+r'_i)/2). It holds also for compressed genuine matching cycles and is independent of inversion of orientation.

Apply it forward for v in P and reverse for i:

```math
F_{vi}=C_0\lambda_v\lambda_i+\frac{B_0\lambda_v}{2}
+\frac{D_P}4(2\lambda_i-N_Y^P(i)),
```

```math
F_{iv}=C_i\lambda_i\lambda_v+\frac{B_C\lambda_i}{2}
+\frac{B_i}4(2\lambda_v-S_Q).
```

Subtract the equality for the two distinct sites v,h in P. All non-lambda-v terms agree on the pair, so

```math
2t\lambda_i+B_0-B_i=0.
```

But B_i=lambda_i(theta_i-C_i)=A_0/lambda_i+B_0+t lambda_i by the Y quadratic. Therefore

```math
\boxed{t=A_0/\lambda_i^2,\qquad
B_i=B_0+2t\lambda_i.}
```

In particular t lambda_i=O(xi^(-1)) and B_i+2t lambda_i=2+O(xi^(-1)) is nonzero. Cancel the now equal terms involving lambda_v in the two formulas for F and use B_C=D_P+t S_P. This gives a useful pair-sum identity

```math
\boxed{B_i S_Q=D_P N_Y^P(i)+2t\lambda_i S_P,}
\qquad
B_i S_P=D_Q N_Y^Q(i)+2t\lambda_i S_Q.
```

This local calculation works for every opposite pair of every actual reverse card; no shared reverse permutations or exterior partner matching between cards are assumed.

## 4. No reverse four-cycle can contain four signed p sites

Suppose one reverse cycle C consists of four X sites. Both pairs use the same forward Y neighbor sum N=N_Y^P(i)=N_Y^Q(i), with N=2/xi+O(xi^(-2)) and hence nonzero. The absolute squared differences within the opposite pairs satisfy

```math
(\lambda_v-\lambda_h)^2=(kD_Q/B_i)^2\quad(v,h\in P),
\qquad
(\lambda_j-\lambda_m)^2=(kD_P/B_i)^2\quad(j,m\in Q).
```

Indeed the successor-minus-predecessor difference at one site of Q is the difference on opposite pair P up to sign. It equals 2 f/B_i by section 2, and f_v=p_v kD_v/2 at X sites. This proves the squared differences, unaffected by reverse normalization.

If t=0, we already have D_P=D_Q. The pair-sum identity gives S_P=S_Q (B_i nonzero), and the squared differences agree. Equal pair sums and squared differences determine the unordered pair of lambda values. Since P,Q are disjoint, this contradicts pairwise distinct full response functions.

If t is nonzero, both opposite pairs have equal products by section 3. If D_P=D_Q, equal squared differences and products give equal squared sums, and since each sum has leading 2/xi they are equal. Again the unordered pairs coincide. Hence D_P-D_Q is nonzero. Subtract the pair-sum identities to obtain

```math
(B_i+2t\lambda_i)(S_Q-S_P)=(D_P-D_Q)N .
```

The equal products and squared difference identities yield

```math
(S_Q-S_P)(S_Q+S_P)
=(k/B_i)^2(D_P-D_Q)(D_P+D_Q).
```

Eliminate the nonzero D_P-D_Q to conclude

```math
\frac{(S_Q+S_P)N}{B_i+2t\lambda_i}
=\frac{k^2(D_P+D_Q)}{B_i^2}.
```

The Laurent leading terms at infinity contradict this equality. On the left, S_Q+S_P=4/xi+O(xi^(-2)), N=2/xi+O(xi^(-2)), denominator=2+O(xi^(-1)); its leading term is 4/xi². On the right, k has order xi^(-2), both D values have finite limit two, and B_i has limit two, so the leading term is 1/xi⁴. These are distinct orders. This excludes any reverse cycle with four X sites.

## 5. The remaining two-plus-two cycles are impossible

Each of the two reverse four-cycles contains zero, two or four X sites, because support occurs in opposite pairs. The signed p support has size at least four. Since four X sites on a cycle have just been excluded, both cycles must have precisely two X and two Z sites. Thus |X|=|Z|=4, with one opposite pair of each type on each cycle.

In a cycle C with P its X pair and Q its Z pair, the full degree identity (I-U²)g=q_i U p from the cross-side square theorem has the following consequence. On the X pair, its adjacent cycle neighbors are Z sites with p=0, so the degree difference of the opposite X sites is zero. On the Z pair, its cycle neighbors are nonzero signed p sites, so the degree difference of opposite Z sites is +/-1. Hence the two X degrees have even sum and the two Z degrees have odd sum.

If t is nonzero, the products of their full lambda pairs are equal. But the coefficient of xi^(-3) in lambda_v lambda_h is g_v+g_h, using the common leading xi^(-1). The even and odd sums cannot agree. Therefore t=0, which also forces A_0=0 by the boxed identity.

It follows that D_P=D_Q on each cycle. The Z coefficient D_Z is common across all four Z sites, so a single rational D suffices for both cycles and all its opposite pairs. Also B_i=B_0. For each of the two cycles the pair-sum identities reduce to

```math
B_i S_Z=D N_Y^X(i),\qquad B_i S_X=D N_Y^Z(i).
```

The two Y neighbor sums are determined solely by i and whether the omitted forward site is in X or Z, not by its reverse cycle. Thus both opposite X pairs have the same full lambda sum. Their squared lambda differences also agree: each is the squared successor difference at a site of its opposite Z pair, hence (2 f_v/B_i)^2 by section 2, and all f_v for v in Z have the same nonzero magnitude up to sign because f_v=kappa c w_v and the prior magnitude theorem holds. The two disjoint X pairs consequently have identical unordered pairs of full lambda functions. This is impossible under pairwise distinctness.

The eight-site coupled-side case is excluded, completing the final distinct-response branch.

## 6. Exact theorem and scope

Combining these branch exclusions with the earlier [ordinary walk-corank-two theorem](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md) yields:

**Theorem.** Every finite simple graph on at least three vertices with ordinary all-ones walk matrix of corank at most two is reconstructible from its ordinary vertex-deleted deck. Every such graph of corank three whose walk matrix has pairwise distinct rows is also reconstructible from its ordinary vertex-deleted deck.

For the corank-three part, after deck alignment any nonzero adjacency difference has rank at most three, cannot have rank one (zero diagonal), and cannot have rank three by the previously proved local triangle obstruction. Hence rank two; its cyclic space splits according to the previously audited prior ProofAtlas cyclic-splitting result. If its difference range is invariant it is excluded by the invariant branch proof. Otherwise the two cyclic dimensions are 2+1 and the signed-line and core reductions exhaust the six- and eight-site possibilities; the previous six-site theorem and the present eight-site theorem contradict both. The row distinctness of the standard walk matrix is equivalent to pairwise distinct full rational response functions, by the Laurent series and Cayley–Hamilton. The statement does not claim that the walk matrix itself without the ordinary deck suffices to reconstruct these graphs.

This is a significant infinite structural partial theorem of the original Kelly–Ulam conjecture. Repeated walk rows at corank three and higher-corank classes remain unresolved. There is no bound on n or assumption of generic full adjacency spectrum. No new catalogue claim or main publication is made pending independent mathematical review.

## Prior art and self-audit

The [ProofAtlas working record, August 2026](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) proposed the corank-two closure, corank-three checkerboard reduction and all-corank cyclic splitting, and explicitly leaves the stratified corank-three finite-core bridge (decoupled and one-sided coupled branches, arbitrary involutive collars) open/audit-sensitive in the reader-facing record. We credit those earlier routes and methods, and do not claim novelty of low-rank normal forms, reflection bounds, or the corank-two proposed conclusion. Its retained full proof is inaccessible, so exact priority of the present distinct-response corank-three closure cannot be asserted. Current related primary papers [Farrugia arXiv:2612.33579v1](https://arxiv.org/pdf/2612.33579) and [Zhu–Yue arXiv:2609.36895v2](https://arxiv.org/pdf/2609.36895) treat corank-two walk-matrix equivalence, not the ordinary-deck statement here. [Shuffling the Deck, arXiv:2604.16567](https://arxiv.org/abs/2604.16567) takes a separate invariant-theory approach; current primary searches and open-problem records found no accepted general reconstruction resolution. The prior-art search is bounded, not a priority certification.

Self-audit:
1. The reductions use actual card isomorphisms only where required. In the eight-site branch every U on X_* is a genuine automorphism of its unchanged induced graph, with exactly two four-cycles; no assumption that exterior labels are fixed or that reverse card partner sets agree across deletions.
2. H=U L_p is a two-dimensional orthogonal complement inside N, from the reflection reversal and U²=-I. Projection of the full response uses its known orthogonality to K. The entire cross matrix into H is computed from the three exterior partners, including the full Y contribution zero; h_i sum -1 ensures its response nonzero. The sign when translating old-to-new U into successor-minus-predecessor mathcal L is minus q_i times the skew part, giving B_i leading +2.
3. M=C_i L integrates to a quadratic on each actual cycle, with no identification of constants across cycles. B_0 and A_0 Laurent bounds follow from one actual low/high pair on Y. For opposite pairs, p,w opposite values ensure D and forward neighbor sums constant within the pair, even for r-only sites. Their common Z coefficient uses the preceding exact sign and magnitude proof.
4. Subtracting the two average-entry equations on opposite sites divides only by their nonzero lambda difference. The definitions of B_i,C_i and the global Y quadratic yield the boxed relation t=A_0/lambda_i² exactly. The pair-sum identity follows without eliminating an unverified variable. Nonzero denominators B_i and B_i+2t lambda_i follow from their finite nonzero limits.
5. On a four-X cycle the opposite-pair squared differences follow from actual neighboring positions and the proportional mathcal L equation; if D values coincide, equal sums or products plus squared differences force repeated full response. If not, the exact identity after cancellation has distinct Laurent orders. In two-plus-two cycles parity of the degree sums follows from the full degree projection and actual opposite positions, not assumed order of unknown degrees. The t=0 pair-sum and common |c w| constraints force repeated full responses across two disjoint X pairs; this compares functions over the rational field, not numerical evaluations.
6. The final theorem is restricted precisely to corank at most two, or corank three with pairwise distinct full responses. No theorem assumes that the full graph has twelve vertices rather than twelve active core coordinates. No independent review or formal verification is claimed, and the general target remains open.
