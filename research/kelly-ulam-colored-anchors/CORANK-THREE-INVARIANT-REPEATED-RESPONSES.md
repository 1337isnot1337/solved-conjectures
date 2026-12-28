# Invariant rank-two switches at walk corank three: repeated responses included

**28 December 2026. Further partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Removes the distinct-response assumption from the invariant difference-range exclusion. The coupled case with repeated full responses remains unresolved. Self-audited only; independent review and formal verification absent. No general reconstruction or priority claim.

## 1. Exact theorem and setup

Let A,A' be ordinary hypomorphic simple graph adjacencies, aligned by matched deleted cards. Let K be their common all-ones walk-invisible space with dimension three, as extracted in the prior [ordinary corank-two proof](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md). For a nonzero rank-two difference with A-invariant range U, write

```math
\Delta=A'-A=pq^T+qp^T,\quad
U=\operatorname{span}(p,q)\subset K,
\quad E'-E=\kappa(pq^T+qp^T),
```

with balanced signed p,q on disjoint supports X,Y and kappa a nonzero rational function in xi. Then **the two graphs must be isomorphic**. This strengthens the distinct-response [invariant-switch exclusion](CORANK-THREE-INVARIANT-SWITCH-EXCLUSION.md).

If either support has size two, the corresponding orthogonal reflection is a literal transposition and already conjugates A to A'. Thus suppose m=|X|>=4 and n=|Y|>=4. The orthogonal complement of U in K is a one-dimensional A-invariant space with some eigenvalue mu, common to A' (Delta vanishes there).

Denote the full response lambda_i=1^TEe_i and diagonal a_i=E_ii. A repeated response lambda_i=lambda_j is equivalent to d=e_i-e_j belonging to K. We first classify where such a repeated pair can be.

## 2. Repeated pairs outside or across the signed supports

If no repeated pair has both or either endpoint in X union Y, the distinct-response invariant proof applies without alteration. In fact it uses distinct slopes only separately on X and Y, never between or among exterior sites; compression through unchanged exterior paired points requires only equality of each site's own old/new fingerprint.

If a repeated pair has one endpoint i in X and the other j outside X union Y, let d=e_i-e_j. Since d belongs to K, its decomposition on U has p coefficient p_i/m, q coefficient zero, with remainder in K intersect U-perpendicular. The cross action of A on U is A p=a p-m q/2, and A q=e q-n p/2. Its action on the spectator line is multiplication by mu. Thus on Y, where d is zero, A d equals -p_i q/2. This has noninteger nonzero coordinates, impossible for the difference of two binary adjacency columns. The same holds interchanging X and Y.

If the repeated pair instead crosses the supports, let i in X and j in Y. Then K=span(p,q,d). For any other repeated pair its two-coordinate difference belongs to this span. A nonzero p coefficient gives at least m-1>=3 nonzero coordinates on X outside i; similarly a nonzero q coefficient gives at least n-1>=3 on Y outside j. Thus d is the only possible two-coordinate direction and this is the unique unordered repeated-response pair.

Using the invariant U and spectator action, there exist scalars alpha,beta such that

```math
A d=\mu d+\alpha p+\beta q,
\qquad A' d=\mu d+(\alpha-q_j)p+(\beta+p_i)q.
```

For both graphs, the p coefficient has integer value of absolute value at most one: examine any site of X other than i, where the adjacency column difference belongs to {-1,0,1} and p is +/-1. At the endpoint i the two displayed p terms, multiplied by p_i, equal -A_{ij}-mu and -A'_{ij}-mu. The edges A_{ij},A'_{ij} are complementary binary values because Delta_{ij}=p_i q_j is nonzero. Their p terms must both belong to {-1,0,1}, which forces mu in {-1,0}. The endpoint j equations give analogous q coefficients.

Choose the one of the two graphs whose ij edge equals -mu (zero if mu=0, one if mu=-1). Its p and q terms are both zero by the endpoint equations, so d is an adjacency eigenvector of eigenvalue mu there. Equivalently i,j are twins in that graph: every other vertex is adjacent to both or neither. In the other graph the p and q coefficients are nonzero because the ij edge differs; it has no twin relation on i,j. No other twin pair is possible in either graph, since an exchangeable twin pair has equal ones walk rows, and the full responses are matched.

This contradiction follows from the following elementary deck-invariance fact, for which we give the complete count argument.

**Twin-pair count lemma.** In a simple graph on N>=8 vertices, the number of unordered pairs with identical neighborhoods outside the pair is determined by the ordinary vertex deck. One can also count adjacent and nonadjacent twins separately.

For each unordered pair define t to be the number of the other N-2 sites adjacent either to both or to neither. Let M_t be its histogram, t=0,...,N-2. For any r=2,...,N-1, the ordinary deck determines the multiset of all induced r-vertex subgraphs (standard double counting of subcards). In all these subgraphs together count pairs that are twins inside that subgraph. A fixed full pair contributes binomial(t,r-2), since only its non-distinguishing other sites may be included. Thus the deck determines all sums sum_t M_t binomial(t,j) for j=0,...,N-3. For adjacent/nonadjacent counts simply restrict the full pair and counted subcard pairs to that edge status.

If two histograms agree on these sums, put b=N-2. Their difference is a scalar multiple of the vector (-1)^(b-t) binomial(b,t): this vector annihilates every displayed binomial moment of degree <b by the binomial finite-difference identity, and the first b columns t=0,...,b-1 form an invertible triangular matrix. The scalar is the integer difference at t=b since the last vector coordinate equals one. For nonzero scalar the positive entries of the difference have sum at least 2^(b-1)=2^(N-3), by the even/odd binomial sums. But each histogram is nonnegative with total at most binomial(N,2), contradicting 2^(N-3)>binomial(N,2) for N>=8 (it holds at eight and persists by induction). Thus the entire histogram is deck determined; its t=b count is the desired twin count. This proves the lemma.

Here N>=m+n>=8, and the two candidate graphs in the crossing repeated-pair case would have respectively one and zero twin pairs, impossible.

## 3. A repeated pair within a single support

It remains to consider a repeated pair i,j within X (exchange X,Y if needed). Then K=span(p,q,d); no repeat can involve Y or exterior coordinates, since a nonzero q coefficient has support at least four there, and every basis vector is supported in X union Y.

If m>=6, any nonzero p coefficient of a vector supported on just two coordinates would give at least m-2>=4 nonzero sites of X outside i,j. Thus d is the unique repeated pair. If m=4, a second repeated pair exists only if p_i=-p_j and the remaining two p sites have opposite signs, with their difference vector proportional to the restriction of p outside i,j. In that case K intersect R^X is the span of the two disjoint pair differences and contains p. Its orthogonal complement to p within that plane is exactly the spectator line K intersect U-perpendicular. Reflection negating the spectator line commutes with A; its product with the reflection negating p is the permutation transposing both disjoint pairs. Since reflection negating p conjugates A to A', their graphs are then isomorphic. Thus for a hypothetical nonisomorphic pair we can assume the repeated pair in X is unique. In particular m>=4 and at least three distinct full lambda values occur on X; Y has pairwise distinct lambda and K intersect R^Y=span(q).

For any omitted v in X, the invariant multiplicity-budget and saturation arguments are valid as in the earlier invariant-switch proof. Briefly, each invisible card eigenspace of multiplicity h supplies at least h-1 full invisible eigenvectors vanishing at v, by orthogonality to the apex neighbor vector and extension by zero. The invariant U has no nonzero eigenvector vanishing at a signed site (its two-line restriction has a nonzero offdiagonal cross coefficient). Thus the sum of h-1 is at most one, by intersecting the full invariant extended eigenspace with U. With the rank-one reflection Q_q and an actual card permutation P, R=Q_q P commutes with the card and fixes its walk space, so rank(R-R^T)<=2 and rank(P-P^T)<=4.

The ordinary paired response/diagonal matching on Y uses globally distinct lambda on that support; compress actual cycles through unchanged exterior paired points. Every compressed cycle is even of length at least four and the sign-weighted full response balance on each gives a relation in K intersect R^Y. Since this is one-dimensional there is only one such cycle. Thus |Y|<=6 by the two nonreal eigenvalue pair budget, using floor((ell-1)/2) pairs for length ell. If |Y|=6, the actual cycle has length exactly six and exhausts the budget. Equality in rank(P-P^T)<=rank(R-R^T)+2 implies range(R-R^T) is contained in range(P-P^T), supported on Y alone. The unique doubled invisible eigenspace gives a nonzero full invisible eigenvector supported there, necessarily a multiple of q, not an eigenvector because of the nonzero cross coupling. Contradiction. Hence |Y|=4.

Degree sign balance on Y and the full-to-local degree transition equation give either all four Y sites of one degree, or two adjacent degrees one site of each q sign at each. In a one-degree band every normalized four-cycle alternates signs, and there are just two possible cycles. There are at least three distinct omitted lambda values on X. Repeating a normalized permutation for two distinct lambda values forces its successor difference vector to be a nonzero scalar multiple of q by subtracting the exact line-intersection equations. This contradicts the alternating signs on opposite sites. Therefore Y has two adjacent degrees and all forward normalized matching cycles coincide, as in the ordinary corank-two proof.

Use this common normalized four-cycle and two distinct omitted lambda values on X. The same exact line-intersection equations imply

```math
a_i=A_Y+B_Y\lambda_i+C\lambda_i^2\ (i\in Y),
\qquad
a_v=B_X\lambda_v+C\lambda_v^2\ (v\in X),\qquad B_X\ne0.
```

The second relation holds even at the repeated pair: it is the row equation for each v, not an interpolation at distinct v. In particular their a values also agree. The forward Y cycle and its neighbor sums are common for all X sites after inversion normalization.

## 4. Remove opposite-sign duplicate points, or exclude a same-sign duplicate transition

Fix any omitted v in Y and consider the two full sites i,j with repeated lambda in X.

If p_i=-p_j, the repeated difference d belongs to K, and its projection onto p is (2p_i/m)p. The spectator projection has zero coordinate on Y (K intersect U-perpendicular lies in X here). On U the full E cross block is -kappa(pq^T+qp^T)/2: its flip by Q_q yields E'-E, so the average has zero cross block in U. It follows that

```math
E_{vi}-E_{vj}=-\kappa q_v p_i.
```

Thus the two old/new resolvent row entries swap exactly, since E'_{vi}=E_{vi}+kappa q_v p_i and E'_{vj}=E_{vj}-kappa q_v p_i. The full lambda and a values are equal at these sites, so their complete paired local fingerprints also swap in this deletion. Cancel these two old and new occurrences, and all unchanged sites outside X, from the two multisets. On X_0=X minus {i,j} there is consequently a paired-point bijection, now with distinct full lambda. X_0 is nonempty because m>=4. Every cycle has even size at least four by the line and signed-balance rules. (If only two sites remain, that is already impossible.)

If p_i=p_j instead, d is perpendicular to U and itself spans the spectator eigenline. For omitted v in Y, E_{vi}=E_{vj}, and the two sites have the same lambda and a; their old paired points are identical, and their new points are also identical to each other, but different from the old point because the nonzero switch changes them in the same direction. Therefore an old-to-new paired-point transition cannot join these two identical-slope sites. Every adjacent pair in any compressed matching cycle on X has distinct lambda. No two-cycle can occur: between distinct slopes the unique intersection prevents it, and between the repeated sites there is no transition at all. All cycles have even size at least four because of the signed p sum. Use a compressed matching from a genuine card permutation. The invariant multiplicity argument (now omit v on Y, reflection on p) gives at most two nonreal pairs, so the compressed cycles have length four or six. The exact line-intersection row equation applies because every cycle edge has distinct lambda. With the quadratic a on X from section 3 it reduces to

```math
(\theta_v-C)\mathcal L=2\kappa p/\lambda_v .
```

Thus the nonzero successor-minus-predecessor vector is proportional to p on each cycle. A six-cycle is impossible even without distinctness on non-adjacent positions: summing mathcal L over one parity subsequence telescopes to zero, while the sum of three +/-1 p signs is nonzero. Every cycle is therefore a four-cycle with opposite signs on opposite positions (mathcal L has opposite values there). The repeated sites of the same sign cannot be opposite, and cannot be adjacent since no transition joins them. Thus every individual cycle has pairwise distinct lambda, even if the repeated pair is in two different cycles.

In either case there exists a reverse four-cycle with distinct responses and opposite p signs at opposite positions. For the opposite-sign cancellation case, use the same quadratic reverse row equation on X_0: it gives mathcal L proportional to p. Since the lambda on each cycle of X_0 are distinct, the earlier closed unit-step parity argument forces length four (no permutation budget on this canceled matching is needed).

## 5. Average-entry reciprocity finishes the within-support case

Take one of the reverse four-cycles with distinct lambda established above, for the fixed omitted v in Y. Denote its neighbor sum at u by N_X(u), and the common forward cycle on Y's neighbor sum at v by N_Y(v). Write D_v=lambda_v(theta_v-C), nonzero by the reverse row equation.

The same two-sided line-intersection average formula as in the ordinary corank-two proof gives, on this four-cycle,

```math
F_{uv}=C\lambda_u\lambda_v+\frac{B_Y\lambda_u}{2}
+\frac{B_X}{4}(2\lambda_v-N_Y(v)),
\qquad
F_{vu}=C\lambda_v\lambda_u+\frac{B_X\lambda_v}{2}
+\frac{D_v}{4}(2\lambda_u-N_X(u)).
```

These use the full quadratic on Y in the forward direction, and the quadratic on the retained cycle in X in the reverse direction. They remain valid when duplicate paired occurrences were canceled, because the remaining paired fingerprints are still genuine and the two points at each retained line are intersections with its predecessor/successor. Symmetry of F gives

```math
D_v N_X(u)=2(D_v-B_Y)\lambda_u+B_X N_Y(v).
```

Opposite sites of this cycle have equal neighbor sums and distinct lambda; subtracting their equations gives D_v=B_Y, nonzero. It follows that N_X is constant on this cycle, hence the sum of lambda values at the two opposite pairs agrees. But the independent cycle-wise signed p-weighted lambda balance, with opposite sites of opposite signs, gives equality of the two other pair sums (one site from each opposite pair on each side). Combining these two equalities forces two full lambda values on the cycle to coincide, contradiction.

We have exhausted all positions of repeated pairs for an invariant rank-two difference at ordinary walk corank three. Any such pair either falls under the distinct active-support proof, is incompatible with binary adjacency, has differing reconstructible twin counts, has a literal conjugating permutation, or yields the within-support contradiction just proved. The coupled rank-two branch with repeated full responses is not covered here.

## Prior art and audit

The [ProofAtlas August 2026 record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) explicitly leaves the corank-three decoupled and coupled finite-core task open, while crediting the earlier rank-two and permutation-spectral framework. Its full retained equations are unavailable; exact priority of this new repeated-profile extension is not asserted. [Farrugia arXiv:2612.33579](https://arxiv.org/pdf/2612.33579) characterizes repeated rows at corank two for the walk-only inversion problem, not this ordinary-deck argument. [Modular Decomposition and the Reconstruction Conjecture, arXiv:1112.1509](https://arxiv.org/abs/1112.1509) and [Skums–Suzdal–Tyshkevich 2010](https://doi.org/10.1016/j.disc.2009.03.007) reconstruct various decomposable graph classes; no general theorem that a graph with a single twin pair is reconstructible is invoked. The twin-count lemma is an elementary binomial inversion consequence of smaller induced subgraph counts; priority uncertain, not claimed as a full reconstruction theorem in its own right. Current bounded primary searches still find general Kelly–Ulam open.

Audit: the spectator line is invariant because the full K and U are symmetric adjacency invariant spaces. For one repeated pair outside a signed support the half-integral column difference is genuinely impossible. In the crossing case unique two-coordinate direction follows from at least three nonzero entries outside each endpoint if its coefficient is used; both p/q endpoint relations give the twin-vector conclusion in exactly one graph. Twin-count inversion uses moments only through r=N-1, integer null-vector scalar, and strict inequality at N=8 onward. No assumption that equal b alone means actual twins. In the same-support case the possible second repeated direction for size four occurs precisely when both signed pairs are balanced; the spectator reflection commutes with A, so the double-transposition conjugation is exact. The support-Y skew saturation only requires distinct lambda on Y and actual paired occurrence compression, not distinct exterior labels. The common normalized forward cycle is forced by Y degrees and at least three distinct omitted lambda on X, and derives the shared a formula on repeated sites. Opposite-sign duplicates cancel as entire old/new paired points by equality of E diagonals and bit-flipped cross response on the invariant U; no claim they are swapped by every actual card isomorphism. The same-sign case has identical old duplicates but new points differ from old, prohibiting adjacent matching of equal slopes; all secants in its compressed cycles thus exist. The cycle length-six obstruction uses parity signed balance even if some non-neighbor lambda values agree. For the remaining distinct four-cycle the reciprocity contradiction uses only that cycle, not global distinctness. All divisions are by nonzero rational functions justified in text. Self-audit only; no independent review, formal verification, or unrestricted solution.
