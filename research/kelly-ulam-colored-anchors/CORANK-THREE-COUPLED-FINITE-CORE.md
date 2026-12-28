# Exact six-or-eight-site coupled core at ordinary walk corank three

**28 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** The remaining distinct-response, one-sided coupled corank-three branch is reduced to two small *structural support sizes* independent of full graph order. Arbitrary involutive collar cycles are permitted. This is a necessary structural theorem, not general reconstruction or a finite-order conjecture claim. Self-audited, no independent review or formal verification.

## 1. Notation and statement

Assume the hypothetical nonisomorphic ordinary deck mates and distinct full responses of [CORANK-THREE-COUPLED-LINE-REDUCTION.md](CORANK-THREE-COUPLED-LINE-REDUCTION.md). In particular K=L_p direct sum span(q), where L_p=span(p,w) is two-dimensional, the pieces have disjoint coordinate supports, and w is orthogonal to the signed p. Write

```math
X=\operatorname{supp}(p),\quad X_*=\operatorname{supp}(p)\cup\operatorname{supp}(w),
\quad Z=X_*\setminus X,\quad Y=\operatorname{supp}(q).
```

The resolvent difference is T=fq^T+qf^T, f=kappa[(z-d)p+c w], c nonzero, kappa=1/det(zI-A_K) with leading term z^(-3). The signed line Y consists of the four sites L+,L-,H+,H- with full degree H=L+1 and one of each sign at each degree. Every v in Z is adjacent to both high sites and neither low site, and the w coordinates on Z sum to zero.

**Necessary conditions.** If Z is nonempty, all w_v for v in Z have the same nonzero magnitude, so |Z| is even and at least two. Further, |X_*| is either six or eight. For *every* actual card isomorphism P after omitting any i in Y, its non-involutory cycles are precisely:
- if |X_*|=6, one six-cycle, or two three-cycles, using all six X_* sites and no other sites;
- if |X_*|=8, two four-cycles, using all eight X_* sites and no other sites.

All other permutation cycles have length at most two. In the six-site case |X|=4 and |Z|=2. In the eight-site case each four-cycle pairs opposite coordinate positions on both p and w, so its active signed p sites number zero, two or four.

These reduce the full unknown-order problem in this branch to active cores of total size ten or twelve plus arbitrary unchanged collar vertices. The remaining equations and collar structure are not asserted solved.

## 2. Two possible signed-line matchings, and the exterior coefficient magnitude

Set lambda_j=b_j, a_j=E_jj, theta_j=a_j/lambda_j^2. Write the signed-line four sites in the order A=L-, B=L+, C=H+, D=H-, so q=(-1,+1,+1,-1). Since q is invisible, -lambda_A+lambda_B+lambda_C-lambda_D=0. The common normalized paired matching on Y for every omitted v in X is the cycle A->B->C->D->A.

For a cycle rho, write L_i=lambda_{rho(i)}-lambda_{rho^{-1}(i)}, M_i=D_{i,rho(i)}-D_{i,rho^{-1}(i)}, with D_{ij}=(a_i-a_j)/(lambda_i-lambda_j). From the weighted lambda relation for q, this common cycle has L=k q where k=lambda_C-lambda_A, with leading term z^(-2) because C has one greater full degree than A. The exact paired-line row equation is

```math
\theta_v L-M=2p_v f_v q/\lambda_v\qquad(v\in X).
```

Consequently M is proportional to L. Let C_0 be the rational scalar M/L. The adjusted consecutive secants D_{ij}-C_0(lambda_i+lambda_j) are constant around the four-cycle, so

```math
a_i=A_0+B_0\lambda_i+C_0\lambda_i^2\quad(i\in Y),
\qquad
\theta_v-C_0=\frac{2p_v f_v}{k\lambda_v}\quad(v\in X).
```

Since f_v has leading term p_v z^(-2) for v in X and lambda_v has leading z^(-1), the last right-hand side is 2z+O(1). Also theta_v=z+O(1), hence C_0=-z+O(1).

Now omit v in Z. Its projection in K is a nonzero multiple of the r endpoint in the earlier normalized tridiagonal basis; no nonzero A_K eigenvector vanishes there. (All three eigenvectors have nonzero r coordinate.) Every invisible card eigenspace is therefore simple by the apex extension argument. For an actual card isomorphism P and the rank-one reflection Q_q on the survivor space, R=Q_q P is symmetric. Thus rank(P-P^T)<=2. The compressed matching on Y is one cycle of four sites, hence the actual P contains exactly one four-cycle on Y, with no migrations and no other nonreal eigenvalue pair.

Because rank(P-P^T)=2, the equation

```math
P-P^T=(Q_q-I)R-R(Q_q-I)
```

implies its range equals span(q,Rq), which contains q. The range of the skew part of a four-cycle consists of the real vectors on that cycle that have opposite values at its opposite positions: the fixed and alternating directions are its orthogonal complement. Thus the q signs are opposite at opposite positions of this actual four-cycle.

Up to inverse, exactly two cycles on A,B,C,D have this sign property: the common A->B->C->D->A, and A->C->B->D->A. The first has L=kq; the second has L=delta q with delta=lambda_B-lambda_A. Reversing either cycle negates its L. The weighted lambda relation above gives these formulas directly. Because a_i has the quadratic form with coefficient C_0, every cycle has M=C_0 L.

The exact unnormalized row equation for omitted v in Z is

```math
(\theta_v-C_0)L=2 f_v q/\lambda_v.
```

Here f_v=kappa c w_v starts at z^(-3), with nonzero leading coefficient c w_v. Since theta_v-C_0=2z+O(1), the scalar coefficient of q in L must have leading term c w_v z^(-3). In particular it cannot be +/-k, which starts at z^(-2). It is therefore +/-delta; delta starts at exactly z^(-3), and |c w_v| equals the same nonzero magnitude of its leading coefficient for every v in Z. Because c is fixed and nonzero, all w_v there have common nonzero magnitude. The zero-sum restriction on Z forces even size.

## 3. Four active coupled sites are impossible

The signed p is balanced and nonzero; |X|>=4 (a signed support of size two would yield equal full b columns). Suppose |X_*|=4. Then X_*=X and p is signed nonzero on all four sites.

In every reverse deletion i in Y, the paired matching on X_* must compress to exactly one four-cycle: all four pairs change, and no compressed one- or two-cycle is possible. Degree sign-balance on X and the full-to-local degree transition rule follow from the signed adjacency row change at i, just as on Y. Since the four-cycle cannot jump a missing degree, the four full degrees either all agree or occupy two adjacent levels with one sign each.

Normalize each reverse matching by inverting it for q_i=-1. Its exact row equation on X is now

```math
\theta_i L- M=2f/\lambda_i .
```

The factors f are the full rational vector, not replaced by constant signed p. If two distinct omitted vertices i,j use the same normalized cycle, subtraction gives

```math
(\theta_i-\theta_j)L=2(1/\lambda_i-1/\lambda_j)f .
```

The right-hand side is nonzero because full responses are distinct. Thus L is a nonzero rational multiple of f. On every four-cycle L has opposite values at opposite sites, hence f, and separately its z-polynomial coefficients p,w after division by kappa, must have opposite values at opposite sites.

If all four X degrees agree, the normalized cycle must alternate signs and there are only two possible alternating cycles. The four omitted i in Y force one repeated matching; p signs then agree at opposite sites, contradicting the required opposite signs. If two adjacent degree levels occur, the normalized four-cycle is unique, so again a matching repeats and p,w both have opposite coordinate values at opposite sites. The two-dimensional L_p would then equal the entire two-dimensional subspace of those opposite-coordinate differences. This subspace includes a vector e_u-e_v on an opposite pair, contrary to distinct full b because L_p is inside K. Thus |X_*| cannot equal four.

By section 2 and even |X|, |X_*| is even and at least six.

## 4. Exact nonreal permutation cores in the reverse deletions

Omit any i in Y. Its K projection lies on the t endpoint of A_K, and no eigenvector of that irreducible tridiagonal matrix vanishes there. Thus each ordinary invisible card eigenspace is simple. The rank-two reflection Q_p negating L_p fixes e_i and conjugates the cards. As above R=Q_p P for a genuine card isomorphism P is symmetric. Consequently

```math
P-P^T=(Q_p-I)R-R(Q_p-I),\qquad \operatorname{rank}(P-P^T)\le4.
```

A permutation cycle of length ell has floor((ell-1)/2) nonreal conjugate eigenvalue pairs. Every compressed cycle on changed sites X_* has length at least three. This uses the distinct slope and change arguments, not that the field-valued f is signed. There are at least six changed sites in total. At most two nonreal pairs are available, so at least two are needed; equality holds. The union of actual non-involutory cycles therefore has one of the following length multisets: (5), (6), (3,3), (3,4), (4,4). The (5) case cannot supply six sites. The total union has size at most eight, proving |X_*| in {6,8}.

We will remove the (3,4) case and all possible migrations in (4,4). The equality in the skew-rank bound implies

```math
\operatorname{range}(P-P^T)=L_p+R L_p,\qquad
L_p\subseteq\operatorname{range}(P-P^T).
```

Indeed each summand of the skew decomposition has image in one of the indicated two-dimensional subspaces, so equality of rank four proves equality with their sum. Further Q_p P Q_p=P^T by symmetry of R=Q_p P, hence Q_p commutes with P+P^T. Its negative eigenspace L_p is preserved by P+P^T. On the nonreal plane of a three-cycle, P+P^T acts by -1; on that of a four-cycle, it acts by 0. The planes consist respectively of sum-zero vectors on the triple, and the opposite-coordinate antisymmetric vectors on the quadruple.

Suppose the actual cycles are a triple and a quadruple. Both must meet X_* (otherwise the total active support is at most four). Each respective plane must therefore have a nonzero projection of L_p. Since P+P^T preserves L_p, and has distinct scalar eigenvalues -1 and 0 on these two planes, L_p is the direct sum of one line in each. In particular the restriction of p to the triple, if nonzero, belongs to K as a vector supported on that triple. It is balanced and ternary, so has precisely two nonzero entries of opposite sign. This violates distinct full b. If it is zero, every active site of the triple belongs to Z. At least three changed sites are needed per compressed cycle, so all three sites of the triple belong to Z. Their w coordinates are nonzero of equal magnitude by section 2, and they sum to zero because w lies in the nonreal plane on the triple. Impossible for three signs. This excludes (3,4).

Suppose the actual cycles are two quadruples. On either quadruple both p and w have opposite-coordinate antisymmetry by the range inclusion. So the set of changed sites (their union of supports) occupies opposite pairs. The cycle must contain at least three such sites if it meets X_*, hence all four. Both cycles meet X_* because there are at least six changed sites. Thus the actual cycles use all eight X_* sites and no others.

Finally (6) and (3,3) have total six sites, so all six are X_* and no migrations occur. In a six-cycle the nonreal range is orthogonal to its constant and alternating directions; hence the coordinate sum of p on each parity class is zero. Each parity class contains three sites, so has at most two nonzero signed p entries. In two three-cycles the range consists of the direct sum of two triple sum-zero planes, again each triple containing at most two nonzero p entries. Since |X|>=4, in either case |X|=4 and |Z|=2. In the (4,4) case the sign count per quadruple is zero, two or four, as stated.

Every permutation outside the specified long cycles is involutive. There is no assumption that the full surrounding graph is bounded, that the involutive collars preserve each original label, or that all those transpositions are automorphisms of the full graph. The remaining task is to exploit compatibility of these card permutations across the four different Y omissions, then the X_* omissions.

## Prior art and audit

[ProofAtlas, August 2026 working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) reports the earlier walk-corank-three one-sided coupled finite-core route and general multiplicity/reflection-rank bounds. It explicitly lists a stratified bad-card finite-core bridge as open, and the retained detailed proof is inaccessible. Those underlying ideas are credited, and no priority claim is made for them. The exact six-or-eight support reduction here combines saturation with paired full/deleted rational fingerprints. Current bounded searches of the exact regime, including [Zhu–Yue arXiv:2609.36895](https://arxiv.org/abs/2609.36895) and [Farrugia arXiv:2612.33579](https://arxiv.org/abs/2612.33579), found the latter concern walk-matrix inversion at corank two rather than ordinary deck reconstruction. General Kelly–Ulam is open.

Self-audit: lambda_C-lambda_A starts at z^(-2) with unit coefficient by adjacent full degree; the corrected normalized order A,B,C,D has L=kq. The quadratic a identity comes from integrated secants, not assumed equality of rooted diagonals. For r-only omissions simplicity follows from the nonzero endpoint eigenvector coordinate, allowing exactly one real four-cycle in the entire actual P; skew-range equality places q in the opposite-antisymmetric plane. A four-cycle with opposite q signs at opposite sites has the two listed orientations up to inverse, so the Laurent leading comparison is exhaustive. For reverse matching on four active sites, f is rational with independent constant coefficient vectors p,w and the repeated-permutation subtraction is valid only for equal normalized cycles; their existence is established by degree patterns. Opposite coordinate antisymmetry of f forces both coefficients separately. In the general reverse-card proof, P skew rank exactly four follows from at least six changed sites and compressed cycle lower bound, not from an assumption of no migrations; saturation gives L_p inside its skew range and symmetry gives invariance under P+P^T. Distinct phases split the (3,4) planes, while (4,4) does not require such a split. Six-cycle parity balance uses orthogonality to both fixed and alternating directions. The cycle count is floor((ell-1)/2), so a seven-cycle is not permitted. This is a partial reduction only, and not independently verified.
