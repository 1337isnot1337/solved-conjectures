# The full ordinary walk-corank-three reconstruction theorem

**28 December 2026. Consolidating partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** This excludes the remaining one-sided coupled rank-two branch with repeated full ones responses. Together with the previous invariant and distinct-response results, it proves ordinary vertex-deck reconstruction at walk corank at most three, without a distinct-row condition. The unrestricted conjecture is still open. Written self-audit only; no independent review, formal verification, or priority claim. Keep on research pending consolidation and the repository's review gate.

## 1. Precise theorem and reductions

**Theorem.** Every finite simple graph on at least three vertices with standard all-ones walk matrix W=[1,A1,...,A^{N-1}1] of rank at least N-3 is determined up to isomorphism by its ordinary multiset of vertex-deleted graphs.

The corank-at-most-two case is established in [ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md). For corank exactly three, align a hypothetical nonisomorphic deck mate A' by the actual matched card occurrences. The full response functions lambda_i=1^T E e_i and diagonal a_i=E_ii, E=(xi I-A)^(-1), are then matched exactly by the standard deck extraction. The common ordinary invisible space K is invariant under both adjacencies and contains the range of their difference. A nonzero symmetric zero-diagonal difference cannot have rank one, and rank three is excluded by [ORDINARY-RANK-THREE-EXCLUSION.md](ORDINARY-RANK-THREE-EXCLUSION.md) (matched degree and local triangle data). Thus its rank is two. The [invariant-rank-two theorem including repeated responses](CORANK-THREE-INVARIANT-REPEATED-RESPONSES.md) excludes the invariant range. The [distinct-response closure](COUPLED-EIGHT-SITE-EXCLUSION.md) excludes the remaining one-sided coupled branch when all full lambda are distinct.

We may thus assume a repeated full response lambda_i=lambda_j and a noninvariant rank-two difference. Use the prior [cyclic splitting](RANK-TWO-CYCLIC-SPLIT.md): K equals the full cyclic space of the signed factors, and splits into disjoint-coordinate invariantly coupled pieces of dimensions two and one. With the signed factors p,q and equal-norm orthogonal w in the two-dimensional piece, write

```math
A'-A=pq^T+qp^T,\quad L_p=\operatorname{span}(p,w),\quad
L_q=\operatorname{span}(q),\quad K=L_p\oplus L_q,
\quad X=\operatorname{supp}(p),\ X_*=\operatorname{supp}(p)\cup\operatorname{supp}(w),
\ Z=X_*\setminus X,\ Y=\operatorname{supp}(q).
```

The factors p,q are balanced and signed; ||p||=||w||, p perpendicular to w. As before

```math
A p=a p+c w-\tfrac12||p||^2 q,\qquad A w=c p+d w,\quad c\ne0,
\qquad E'-E=fq^T+qf^T,\quad f=\kappa[(\xi-d)p+c w],
```

with kappa leading xi^(-3). The two reflections negating the entire L_p or entire L_q both conjugate A to A'. If |Y|=2 the latter reflection is a permutation and the graphs are isomorphic. Hence |Y|>=4.

## 2. Classify the position of a repeated full response

The difference vector b=e_i-e_j for equal full lambda belongs to K. Since both L_p and L_q consist of balanced vectors, are supported on disjoint pieces, and K is zero outside X_* union Y, b must be supported in one single piece. In L_q its two-site support would force |Y|=2. Thus b belongs to L_p, and Y has pairwise distinct full lambda.

The reflection Q_b negating the b line is the literal transposition of i,j. Let u be the orthogonal projection of p onto b-perpendicular:

```math
u=p-\tfrac12(p_i-p_j)b .
```

First suppose u is nonzero, so L_p=span(b,u) is an orthogonal direct sum. The full reflection negating L_p is Q_b Q_u. Conjugating A' by the actual permutation Q_b gives another binary adjacency A''=Q_u A Q_u. Across L_p and the q sites the original A has rank-one coupling -p q^T/2. Conjugation by Q_u flips its u component, hence the difference A''-A across those coordinate sets is exactly u q^T. Thus all u coordinates must be ternary in {0,+1,-1}.

It is impossible that exactly one of p_i,p_j is nonzero: the two u coordinates there would be equal half-integers of magnitude 1/2. It is also impossible that p_i=p_j is nonzero. In that case u=p and w is a nonzero scalar multiple of b by orthogonality, so conjugation by Q_u=Q_p, the reflection on the p line alone, would change the diagonal at i by -4p_i c w_i/||p||², nonzero. Indeed A p-a p=c w-||p||²q/2, and the difference of conjugating by that reflection is -2(p(Ap-ap)^T+(Ap-ap)p^T)/||p||². This contradicts zero diagonal of A'' and A.

Therefore for u nonzero either:
- p_i=-p_j are nonzero. Here X_*=X because L_p=span(p,b) and both vectors are supported in X. Away from the repeated pair, w is proportional to p. If |X|=4, u is the other balanced two-site signed vector, so reflection negating all L_p is the product of two disjoint transpositions, an isomorphism. Exclude this, so |X|>=6.
- p_i=p_j=0. Here u=p and w is proportional to b, disjoint from p, with Z exactly {i,j}. In particular |X|>=4 unless p itself has support two, in which case the full L_p reflection is again a double transposition, an isomorphism.

In either nonisomorphic case the repeated pair is unique. For the first case any nonzero p coefficient in a vector in span(p,b) has at least four nonzero coordinates away from the pair, since |X|>=6. In the second case any nonzero p coefficient has at least four nonzero coordinates disjoint from the pair. Since q cannot support a two-site direction and no crossing two-site vector lies in K, no other repeat occurs.

Now suppose u=0, so p is proportional to b and X={i,j}. In this case Q_b Q_{L_p} is the reflection on the w line, and A''=Q_w A Q_w is binary. Because A w=c p+d w, its difference from A is -2c(wp^T+pw^T)/||w||². Zero diagonal forces w_i=w_j=0, and its cross entries to the signed p sites force all nonzero w coordinates to have the same magnitude. Thus X_*=X direct union Z, with w supported on Z and balanced there. If |Z|=2, again the full L_p reflection is a double transposition, so assume |Z|>=4. The only repeated pair is X itself, by disjoint support and the fact that the w and q lines each have at least four nonzero coordinates.

Consequently in every possible nonisomorphic repeated-response coupled case there is exactly one repeated pair, both its p and w coordinates are opposite on the pair, so f_i=-f_j nonzero, and all other full lambda are distinct.

## 3. The signed line has four sites at two adjacent degrees, including when |X|=2

In the normalized basis p/||p||,w/||w||,q/||q|| of K, A has matrix

```math
\begin{pmatrix}
a&c&b_0\\c&d&0\\b_0&0&e
\end{pmatrix},\qquad b_0=-||p||||q||/2\ne0,\quad c\ne0.
```

Every eigenvector has nonzero w and q coefficients; the p/w coefficient ratio is (mu-d)/c for eigenvalue mu. These distinct ratios and the nonzero endpoint coefficients give simple spectrum on K, and for each omitted v in X_* at most one full invisible eigenvector vanishes at v. This is exactly the argument from [CORANK-THREE-COUPLED-LINE-REDUCTION.md](CORANK-THREE-COUPLED-LINE-REDUCTION.md); it does not require the full lambda to be distinct on X_*.

Consequently for any omitted v in X_* the card invisible multiplicity excess sum(h_mu-1) is at most one, by extending vectors orthogonal to the apex neighbor vector. The rank-one reflection Q_q conjugates these cards, so for an actual permutation P the orthogonal R=Q_q P commutes with the card, fixes its walk space, and rank(R-R^T)<=2. Hence rank(P-P^T)<=4. All paired points differ on Y, all full lambda there are distinct, and matching actual P compressed through unchanged points yields cycles of even length at least four. Each compressed cycle gives a restriction of q in K, and K intersect R^Y=span(q), so the cycle on Y is unique. As before its size is at most six; if six, saturation of the skew bound forces a full invisible eigenvector supported on Y alone (the unique doubled invisible card eigenspace extends by zero), a nonzero multiple of q, which is not an eigenvector. Thus |Y|=4.

Choose any omitted v in X. The sign-balanced adjacency switch on Y gives per-degree sign balance and the ordinary degree-transition equation on the unique compressed cycle. Therefore Y has either four sites of equal full degree or two adjacent full degrees with one site of each sign.

If |X|>=4, at least three omitted X sites have distinct full lambda in the nonisomorphic cases of section 2. In the equal-degree case each normalized four-cycle on Y alternates signs, with only two possibilities, hence two distinct omitted lambda values must share that normalized cycle. The exact line equation

```math
\theta_v\mathcal L-\mathcal M=2p_v f_v q/\lambda_v
```

for this shared cycle uses theta_v=a_v/lambda_v². Its nonzero mathcal L cannot be a scalar multiple of q (opposite mathcal L values and same q signs at opposite positions). Subtract the two row equations: both theta_v=theta_h and p_v f_v/lambda_v=p_h f_h/lambda_h must hold. Since theta_v=xi-2g_v+O(xi^(-1)), this gives equal full degrees g_v=g_h. The second equality after cancelling kappa says

```math
\frac{\xi-d+c p_v w_v}{\lambda_v}
=\frac{\xi-d+c p_h w_h}{\lambda_h}.
```

Comparison of xi coefficients (lambda_v=1/xi+g_v/xi²+...) forces p_v w_v=p_h w_h since c is nonzero and degrees equal. Numerators equal, so lambda_v=lambda_h, contrary to their selected distinctness. Equal full Y degrees are impossible.

**The exceptional |X|=2 case.** Here w is supported on Z disjoint from X, with |Z|>=4. Suppose all Y degrees agree. Omit either of the two X sites v. The unique compressed cycle on Y is alternating in q signs. Consider an actual P supplying it.

If rank(P-P^T)=2, the actual cycle must be exactly a four-cycle on Y with every other cycle of length at most two. Alternating signs place q in its real alternating (-1) eigendirection. Hence Q_q commutes with P and fixes its nonreal plane on Y. It follows that R=Q_q P has skew range exactly that same plane, of dimension two supported on Y. The R multiplicity budget then makes this the unique doubled invisible card eigenspace. Extending a nonzero vector from that plane orthogonal to the apex neighbor gives a full invisible eigenvector supported on Y, impossible since K intersect R^Y=span(q) and q is not an eigenvector.

If rank(P-P^T)=4, saturation again gives range(R-R^T) contained in range(P-P^T) and a full nonzero invisible eigenvector h with h_v=0 supported in the union of P's non-involutory cycles. Since v is one of the p pair and w,q vanish there, the p coefficient of h is zero. The nonzero endpoint coefficients of a K eigenvector then make its support exactly Z union Y. This has at least eight sites. With two nonreal eigenvalue pairs the only possible cycle multiset with that many sites is two four-cycles, using exactly Z union Y (so |Z|=4). The compressed four-cycle on Y forces one actual four-cycle on Y, and it is alternating in q signs. On a four-cycle the skew range consists of vectors taking opposite values at opposite positions. But the Y restriction of h is a nonzero multiple of q, whose signs are equal at opposite positions, contradiction. The skew rank cannot be zero because the compressed cycle has length four. This excludes all possibilities in the |X|=2 equal-degree case, without assuming simplicity of the card spectrum.

Thus in every case Y has the adjacent degrees L,H=L+1, with sites A=L-, B=L+, C=H+, D=H-. In every omitted v in X the normalized compressed matching is the unique cycle rho_1=A->B->C->D->A, from degree transitions and no two-cycles.

## 4. Forward quadratic data for the one repeated pair

Write k=lambda_C-lambda_A=xi^(-2)+O(xi^(-3)). The signed lambda balance on Y implies that the successor-minus-predecessor vector of rho_1 is k q, independently of any repeat on X. Its exact row equation gives its secant-difference vector proportional to this vector. Integrating the adjusted secants as before yields common constants

```math
a_j=A_Y+B_Y\lambda_j+C_0\lambda_j^2\quad(j\in Y),
\qquad C_0=-\xi+O(1),
\qquad a_v=C_0\lambda_v^2+D_v\lambda_v,\quad
D_v=2p_vf_v/k\quad(v\in X).
```

The leading C_0 follows from theta_v-C_0=2p_vf_v/(k lambda_v)=2xi+O(1), theta_v=xi+O(1). These statements only need one forward row on X; they hold also when its two X sites have equal full lambda.

For v in Z the actual adjacency row to Y is unchanged, but all local paired points change since f_v is nonzero. The unique compressed Y cycle of length four preserves their unchanged local degrees; hence all four local degrees coincide and v is adjacent to both high sites and neither low site. More importantly, v projects in K only on the w endpoint, so no K eigenvector vanishes there. Its card has simple invisible eigenspaces and at most one nonreal P pair, as in the prior finite-core proof. Thus its actual Y cycle is exactly a four-cycle, and skew-rank equality for the rank-one reflector with symmetric R forces q in the nonreal plane of that cycle. Its opposite q signs are therefore opposite at opposite sites.

There are just two such cycles up to inverse: rho_1 above and rho_2=A->C->B->D->A, with successor differences k q and delta q respectively, delta=lambda_B-lambda_A. Since the diagonal quadratic on Y applies to either, the exact forward equation is

```math
(\theta_v-C_0)\mathcal L=2f_v q/\lambda_v .
```

Here f_v=kappa c w_v starts at xi^(-3), and theta_v-C_0=2xi+O(1). Hence the scalar multiplying q in mathcal L starts at xi^(-3), so the actual matching must be rho_2 or inverse, and delta has that order with leading coefficient of magnitude |c w_v|. Consequently |w_v| is the same for all v in Z, and their forward coefficient

```math
D_v=\lambda_v(\theta_v-C_0)=2f_v/(+\delta\ \text{or}\ -\delta)
```

is the **same rational function on all of Z**: the sign is chosen by the leading term D_v=2+O(xi^(-1)), while f_v=kappa c w_v has common absolute coefficient. This repeats the necessary part of the earlier magnitude theorem without imposing distinct full lambda outside Y.

The unique repeated pair i,j lies simultaneously in X or simultaneously in Z by the classification. It satisfies p_i=-p_j, w_i=-w_j, f_i=-f_j, so its coefficients D_i,D_j coincide (use p_i f_i=p_j f_j on X or the common Z coefficient). Since lambda_i=lambda_j, its a values coincide also.

## 5. Cancel the repeated pair and finish reciprocity

Omit any v in Y. By conjugation of the resolvent with reflection negating L_p, its L_p projection in the column E e_v is -q_v f/2. The repeated difference b=e_i-e_j lies in L_p, so

```math
E_{vi}-E_{vj}=-q_v(f_i-f_j)/2=-q_v f_i.
```

As E'_{vi}=E_{vi}+q_v f_i and E'_{vj}=E_{vj}-q_v f_i, the two old/new entries swap exactly. Their lambda and a agree, so the full paired local fingerprints also swap. Cancel those two occurrences and all unchanged sites outside X_* in the paired multisets. The remaining active set X_0=X_* minus {i,j} has pairwise distinct full lambda.

By section 2, on X_0 the rational factor f is a nonzero rational scalar phi times a constant balanced signed vector s, and the forward coefficients D_u are one common scalar D for all u in X_0. More explicitly:
- If the duplicate pair has opposite nonzero p and |X|>=6, X_0=X minus that pair, w is proportional to p on X_0, and f=phi p restricted there. D_u=2p_u f_u/k is constant.
- If the duplicate pair is Z and |X|>=4, w is supported just on that pair, X_0=X, f=kappa(xi-d)p there and all D_u are constant.
- If p is supported on the duplicate pair, X_0=Z, w is a constant-magnitude balanced signed vector there, and f=kappa c w = phi s. The common Z coefficient is D.

In every case X_0 is nonempty with at least four sites, and its exact diagonal quadratic is a_u=C_0 lambda_u²+D lambda_u. The forward Y matching for u in X_0 is the same up to inversion for every u (rho_1 in the first two cases, rho_2 in the last), with common neighbor sum N_Y(v) at omitted v. These forward matches need not preserve actual survivor labels.

After cancellation there is a genuine paired-point bijection on X_0 for each reverse omitted v in Y. Its cycle lengths are even >=4, since slopes are distinct and cycle sum of the nonzero scalar times signed s is zero. The reverse normalized row equation on this set is

```math
(\theta_v-C_0)\mathcal L=2\phi s/\lambda_v .
```

Here the quadratic on X_0 gives mathcal M=C_0 mathcal L, and the right side is nonzero, so mathcal L is a nonzero scalar times s. The closed unit-step parity argument (distinct lambda on each cycle) forces every cycle to have length four and opposite s signs at opposite positions. Each cycle also has zero s-weighted full lambda sum by the paired-point balance.

Take any one of those cycles; set N_X(u) its neighbor lambda sum at u, and D_v=lambda_v(theta_v-C_0), nonzero by the reverse equation. The same average-entry line-intersection formula in the two directions gives

```math
F_{uv}=C_0\lambda_u\lambda_v+\frac{B_Y\lambda_u}{2}
+\frac{D}{4}(2\lambda_v-N_Y(v)),
\qquad
F_{vu}=C_0\lambda_v\lambda_u+\frac{D\lambda_v}{2}
+\frac{D_v}{4}(2\lambda_u-N_X(u)).
```

Using symmetry and subtracting these expressions,

```math
D_v N_X(u)=2(D_v-B_Y)\lambda_u+D N_Y(v).
```

Opposite sites have identical N_X and distinct lambda, forcing D_v=B_Y, nonzero. Hence N_X is constant across the cycle, i.e. the two opposite-pair lambda sums agree. The cycle-wise signed lambda balance with opposite signs at opposite positions gives equality of adjacent-pair sums as well. These two equalities force two lambda values on the four-cycle to coincide, contradiction.

This excludes every remaining repeated-response coupled case and proves the theorem of section 1, with no restriction on repeated rows. All arguments above are about ordinary vertex-deck equality, not just walk-matrix equivalence, and there is no graph-order bound.

## 6. Prior art, exact boundary, and self-audit

The [ProofAtlas August 2026 graph reconstruction working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) proposed the corank-two closure, corank-three checkerboard reduction, and cyclic splitting, and explicitly records the decoupled/one-sided coupled corank-three finite-core bridge as open/audit-sensitive. We credit that earlier direction, spectral permutation bounds and normal forms. Its full underlying proof is unavailable; no priority is asserted for the corank-two proposal or this corank-three closure without exact comparison. [Farrugia arXiv:2612.33579v1](https://arxiv.org/pdf/2612.33579) and [Zhu–Yue arXiv:2609.36895v2](https://arxiv.org/pdf/2609.36895) concern corank-two walk-matrix inversion rather than ordinary decks. [Wang–Wen–Guo 2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) proves previous criteria using almost-controllable cards, not invoked here. [Shuffling the Deck, arXiv:2604.16567](https://arxiv.org/pdf/2604.16567) takes a separate invariant-theoretic approach. Current bounded primary-source and proof-registry review found no accepted general Kelly–Ulam resolution. The theorem above is an infinite structural partial result, not the original unrestricted conjecture or first-priority certification. Independent review required before main publication.

Self-audit:
1. All graph differences are aligned to actual deleted card occurrences except for A'', which is used only as a binary adjacency conjugate to classify the repeated pair. A'' is never assumed to retain the matched card labels. K and L_p,L_q are obtained from the full spectral cyclic-splitting theorem, and every vector in each piece is balanced.
2. The two-site repeated difference cannot cross pieces because its singleton projections would be unbalanced. In L_p its transposition commutes with negation of the entire piece. The residual reflection on u follows from an orthogonal direct sum; its cross change to q is u q^T, giving the exact ternary test. If p_i=p_j nonzero the diagonal test uses the actual c nonzero internal coupling and w proportional to the duplicate difference. For p proportional to that difference, the analogous residual w reflection gives disjoint signed supports and uniform w magnitude by the binary cross entries. Two disjoint pair differences give a literal reflection permutation, not merely a cospectral similarity. These cases establish uniqueness of the duplicate and the opposite coefficients there.
3. The q-side cycle compression and multiplicity saturation require only distinct full lambda on Y, which was proved. The simple spectrum assertion is for the explicit three-dimensional K restriction only; card repeated eigenvalues are handled by extension and the skew bound. For |X|=2 and equal Y degrees, the rank-two skew case Q_q commutes with P because q is its alternating real eigenvector on the sole Y four-cycle; the rank-four case forces a full eigenvector supported on Z union Y and hence two four-cycles, impossible by alternating q on its Y cycle. The eigenvector has no p coordinate because the omitted p site has w=q=0, and nonzero endpoint coordinates by the nonzero tridiagonal couplings. All possible nonreal cycle lengths within the budget are accounted for.
4. The forward four-site quadratic follows from the unique adjacent-degree normalized Y matching and signed lambda balance, not from distinct omitted sites on X. The r-only matching is exactly one four-cycle with opposite q signs at opposite positions by card simplicity and range saturation. The alternative rho_2 and uniform coefficient follow by leading orders; the argument needs only distinct slopes on Y. The pair has equal a because its D coefficients and lambda agree, in each of the classified cases.
5. Cancellation concerns complete paired fingerprints for the repeated pair; it follows from actual resolvent cross projection onto L_p and opposite f values. No assertion of an actual transposition inside every card is needed. The remaining signed support and its common D are explicitly given in the three cases. Its repeated-direction cancellation is valid even when the remaining matching does not coincide with a restriction of a graph isomorphism. The parity cycles of the remaining distinct lambda set force four-cycles and use the scalar times signed factor correctly.
6. The average-resolvent entries and both directions' quadratic coefficients are computed from actual paired point intersections. Opposite neighbor sums and distinct lambda yield D_v=B_Y without division by a potentially zero B_Y; D_v was already shown nonzero. Constant neighbor sum and signed balance contradict distinct lambda. All cases with repeated responses are exhausted only after the present proof and the separately audited invariant-repeated file. The unrestricted conjecture remains open; no publication gate is bypassed.
