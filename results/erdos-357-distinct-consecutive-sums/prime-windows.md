# Aligning sums of prime lengths

[Question and earlier bounds](README.md) · [Erdős 357](https://www.erdosproblems.com/357) · [Issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349)

Let $`1\le a_1\lt\cdots\lt a_m\le N`$ be integers with all nonempty consecutive sums distinct. Put $`S_0=0`$ and $`S_i=\sum_{j=1}^i a_j`$. The Erdős–Harzheim question asks whether $`m=o(N)`$ necessarily. We prove obstructions to a positive-density example. The unrestricted question remains open.

* If the marks $S_i$ are within bounded error of quadratics on disjoint runs of length at least $L$, with a common real second derivative, the runs cover $`O(N\log\log L/\log L)`$ terms. The linear and constant coefficients may vary freely.
* A more general obstruction allows the second derivative to vary with the normalized value of the term, and also allows growing errors in sums of prime length. In particular no positive proportion of terms can lie on a stretch of marks within bounded distance of $`N^2 F(i/N)`$ for a real polynomial $F$ of bounded degree. Even its coefficients can depend on $N$.

The idea is to work with one arithmetic progression of sums per prime per run. At a location covered by many such progressions, we can arrange for too many **distinct** sums to be near one real number.

**Periodic gaps.** [Yi Yu, Theorem 1](https://zenodo.org/records/24765759/files/ext_erdosproblems_357_bigtheta_version_sc_ext2.pdf#page=2) fixes a period of positive gaps and the starting residue modulo their sum. For a mean gap $`u`$ a finite congruence test gives an integer $`d`$ such that the maximum length is $`2\sqrt{dN/u}+O(N^{1/4})`$. This gives a sharper bound on a single run with that fixed pattern. The estimates here also treat many disjoint runs with bounded errors in the partial sums.

**Two possible errors.** [Yu’s prefix estimate](https://zenodo.org/records/24705677/files/ext_erdosproblems_357_i_sc_ext1.pdf#page=2) gives a power saving in a special case. Let $`x_1<\cdots<x_k`$ be integers in $`[1,N]`$ whose gaps have at most $`m-1`$ strict descents or at most $`m-1`$ strict ascents, with $`1\le m\le N`$. If every $`\sum_{i\le j}(a_i-x_i)`$ is zero or one and $`a`$ has distinct consecutive sums, then $`k-1\ll N^{4/5}m^{1/5}`$. Here the polynomial corollary allows any fixed bound on the errors, with a polynomial model for the partial sums.

## 1. A finite estimate for one common slope

A run is an interval $I$ of term indices. For $`[i,i+p-1]\subset I`$ write

```math
D_p(i)=S_{i+p-1}-S_{i-1}.
```

For fixed $p$, consecutive values of $D_p$ increase by $`a_{i+p}-a_i\ge p`$. Across all $p$ and $i$ each integer can occur only once.

Take disjoint runs of total length $M$, each of length at least $L$. Fix $`\lambda>0`$. Let $\mathcal P$ be the primes in $`[H,2H]`$, let $`P=\prod_{p\in\mathcal P}p`$, and suppose the following estimate holds on every run for every $`p\in\mathcal P`$ and every allowed start, with arbitrary real offsets $b_{I,p}$.

```math
\left|D_p(i)-b_{I,p}-\lambda p i\right|\le E.
\tag{1}
```

If $`H\ge2`$, $`\mathcal P\ne\varnothing`$ and $`L\ge 8H+8(E+\lambda P+\lambda+1)`$, then

```math
 M \le \frac{4N(2E+\lambda+1)}{|\mathcal P|}.
 \tag{2}
```

**Proof.** For each $p$ and each run, take the interval from the first to the last actual $p$-sum in the run. Trim a distance $`T=E+\lambda P+\lambda+1`$ from both ends. The remaining length is at least $`p(|I|-p)-2T\ge p|I|/2`$. For fixed $p$ the intervals are disjoint. Integration on $`[0,2HN]`$ gives a point $y$ belonging to intervals for at least $`M|\mathcal P|/(4N)`$ distinct primes. Retain those primes and the corresponding offsets $b_p$.

For each retained prime round $`b_p/\lambda`$ to an integer $r_p$. Solve $`t\equiv r_p\pmod p`$ simultaneously by the Chinese remainder theorem. A solution satisfies $`|\lambda t-y|\le\lambda P/2`$, by translating by the product of the retained primes. Then $`i=(t-r_p)/p`$ is an integer and

```math
 \left|b_p+\lambda p i-\lambda t\right|\le\lambda/2.
```

The first and last predicted sums differ from the actual endpoints by at most $E$. The trimming therefore puts this predicted sum between them, so $i$ is an allowed start. The actual sums now lie within $`E+\lambda/2`$ of $\lambda t$. That interval contains at most $`2E+\lambda+1`$ distinct integers. This proves (2).

**Consequence.** Suppose throughout each run, including the mark immediately preceding it,

```math
 \left|S_j-u_I-v_I j-\lambda j^2/2\right|\le C .
```

Taking differences gives (1) with $`E=2C`$. Choose $`H=\lfloor(\log L)/4\rfloor`$. The prime number theorem gives $`|\mathcal P|\sim H/\log H`$ and $`\log P\sim H`$, so the length condition holds for large $L$ and

```math
 M\ll_{\lambda,C} N\frac{\log\log L}{\log L}.
```

The conclusion $`M=o(N)`$ still holds if (1) is known only at this scale with $`E=o(H/\log H)`$. The same proof works uniformly for a common slope in a fixed bounded positive range. A bounded number of common slopes is handled by addition.

## 2. Slopes that vary across the runs

Here is a condition on a continuous positive function $`\kappa`$ on a closed interval $`J\subset(0,1]`$ of positive length. Write $`w=1/\kappa`$. For each finite nonempty set of primes $\mathcal Q$ consider $x$ with $`x/p\in J`$ for all $`p\in\mathcal Q`$. We require that for almost every such $x$ there is an integer $`d\ge1`$ for which **every** integer relation obeys

```math
 \sum_{p\in\mathcal Q}n_p\,\frac{w(x/p)}p=0
 \quad\Longrightarrow\quad
 \sum_{p\in\mathcal Q}\frac{n_p}{p^d}=0 .
 \tag{3}
```

The integer $d$ can depend on $x$ and $\mathcal Q$. In particular rational independence on the left suffices. Section 3 gives examples.

**Theorem.** Let $`N\to\infty`$ and take disjoint runs whose minimum length tends to infinity. Suppose all their $`a_i/N`$ belong to $J$. On each run let $`\lambda_I>0`$ satisfy

```math
 \sup_{I,\ i\in I}|\lambda_I-\kappa(a_i/N)|\longrightarrow0.
 \tag{4}
```

For every fixed sufficiently large $H$ suppose that, for all sufficiently large $N$, (1) holds with $\lambda_I$ in place of $\lambda$ and with $`E=E_H=o(H/\log H)`$ as $H$ tends to infinity. All offsets can vary with the run, prime and parameters. If (3) holds, then $`M=o(N)`$.

**Simultaneous approximation.** For $x,\mathcal Q,d$ satisfying (3), put $`\omega_p=w(x/p)/p`$. For arbitrary real phases $\theta_p$ there exists a real $u$ such that

```math
 \|u\omega_p-\theta_p\|_{\mathbb R/\mathbb Z}\lt 1/p
 \qquad (p\in\mathcal Q).
 \tag{5}
```

Indeed the closure of the real line $`u\mapsto(u\omega_p)_p`$ on the torus contains every point $`(t/p^d)_p`$. By [Kronecker's theorem](https://encyclopediaofmath.org/wiki/Kronecker_theorem), the closure is characterized by the integer characters trivial on the line, exactly those on the left of (3). Alternatively, take a real multiple of the frequency vector avoiding the countably many nonzero integer resonances and apply the cyclic version of the theorem. Choose an integer $t$ congruent modulo $p^d$ to the nearest integer to $`p^d\theta_p`$ for each $p$. These congruences are compatible. This puts each coordinate within $`1/(2p^d)`$ of its phase. Approximate this point sufficiently closely by the real line.

**Proof of the theorem.** Suppose $`M\ge\delta N`$ on a subsequence for some $`\delta>0`$. Fix $H$ so large that, writing $`K=\max_J\kappa`$,

```math
 \delta|\mathcal P|/8>2(E_H+2K+1)+1 .
```

This is possible by the prime number theorem. For each $N$ form the intervals of actual sums from Section 1, now trimming the square root of the minimum run length from each end. Divide the resulting intervals by $N$. For large $N$ the integral of the multiplicity on $`[0,2H]`$ is at least $`\delta H|\mathcal P|/2`$, since each trimmed interval before scaling has length at least $`p|I|/2`$. The multiplicity is bounded by $`|\mathcal P|`$. Thus a set of measure at least $`\delta H/4`$ has multiplicity at least $`\delta|\mathcal P|/8`$.

The limsup of these sets has at least that measure by continuity from above applied to the tail unions. Pick a point $x$ there outside all exceptional null sets in (3) for the finitely many subsets of $\mathcal P$. On a further subsequence the same set $\mathcal Q$ of at least $`\delta|\mathcal P|/8`$ primes covers $x$. The corresponding runs $I(p,N)$ can change. Since $Nx$ lies between two $p$-sums of terms with normalized values in $J$, we have $`x/p\in J`$.

For each retained prime, the run slope $`\lambda_{I(p,N)}`$ tends to $`\kappa(x/p)`$. To see this, consecutive actual $p$-sums on the run have spacing at most $`p\lambda_{I(p,N)}+2E_H=O_H(1)`$ by (1), (4) and compactness. Take the last such sum at or below $Nx$. It has a successor by trimming. Its terms span at most the spacing to that successor, since the spacing equals $`a_{i+p}-a_i`$. Thus each of those terms divided by $N$ tends to $x/p$. Now use (4).

Abbreviate the actual slopes and offsets by $\lambda_{p,N}$ and $b_{p,N}$. By compactness pass to a further subsequence on which

```math
 (b_{p,N}-Nx)/(p\lambda_{p,N})\pmod 1
 \ \longrightarrow\ \theta_p\pmod 1
 \qquad(p\in\mathcal Q).
```

Apply (5) once to these limiting phases. For all sufficiently large $N$ there are integers $i_p$ with

```math
 |b_{p,N}+p\lambda_{p,N}i_p-(Nx+u)|\le 2K+1 .
```

Indeed the distance modulo one of the scaled target to the scaled offset has limit strictly below $1/p$. The shift $u$ is fixed before $N$ tends to infinity, so the growing margins ensure that every $i_p$ is an allowed start, just as in Section 1. The actual sums lie within $`E_H+2K+1`$ of $`Nx+u`$. The choice of $H$ contradicts distinctness.

## 3. Curvature from analytic functions and polynomials

**Taylor coefficients.** Suppose $w$ is real analytic on a connected open interval containing $J$ and zero. A nonzero coefficient of $`t^{d-1}`$ in its Taylor expansion proves (3). Indeed there are only countably many integer combinations on the left, each analytic on the common interval. Outside a null set only identities can vanish, and comparison of that coefficient gives the required relation. The same argument applies to a Laurent expansion with a nonzero coefficient of nonnegative degree if continuation to zero along the positive axis is available, with the expansion valid on some punctured neighborhood of zero.

**Polynomial inverse branches.** Suppose $g$ is an inverse branch of a nonconstant real polynomial $Q$ on $J$, with $`Q'(g(t))>0`$ there. Then $`w(t)=g'(t)=1/Q'(g(t))`$ satisfies (3). For $Q$ linear this follows from the constant case. We give details for degree $`r\ge2`$, since the chosen branch need not extend to zero.

As above a relation on a positive-measure set would be an analytic identity on the interior of the common interval. A common interval of measure zero needs no argument. Integrating the identity gives

```math
 \sum_{p\in\mathcal Q} n_p g(x/p)=\text{constant}.
```

Choose a starting point in the interior avoiding the finite union of the critical values of $Q$ multiplied by primes in $\mathcal Q$, including the nonreal critical values. Continue all the branches along a common complex path avoiding this finite set and then along the positive real ray to infinity. Such continuation is possible since the roots of $`Q(z)=x/p`$ stay simple and bounded on each compact segment of the path. The identity continues with them.

If $c$ is the leading coefficient of $Q$, choose a complex number $\gamma$ with $`c\gamma^r=1`$. Along the final ray each continued branch satisfies

```math
 g(x/p)=\gamma\zeta_p (x/p)^{1/r}(1+o(1)),
 \qquad \zeta_p^r=1.
```

Indeed, scaling the polynomial equation by $`(x/p)^{1/r}`$ in its variable gives a limiting equation with distinct roots. A continuous branch stays near one of those roots after their neighborhoods separate. Dividing the identity by $`\gamma x^{1/r}`$ gives $`\sum_p n_p\zeta_p p^{-1/r}=0`$.

The positive radicals $`p^{-1/r}`$ for distinct primes are linearly independent even over the field $F$ generated by the roots of unity of order $r$. Here is a short proof. Over $F$ their compositum is a finite Galois extension, being a splitting field. Its automorphisms multiply each radical by a character value in $F$. Two characters could agree only if a ratio $`(q/p)^{1/r}`$ lay in $F$. For $r=2$ this is impossible since $`F=\mathbb Q`$. For $r>2$, complex conjugation commutes with every automorphism of the abelian extension $`F/\mathbb Q`$, so all conjugates of such a real ratio in $F$ would be real. They would agree up to sign, making its square rational. This contradicts the valuation at $p$ since $`r\nmid 2`$. Distinct characters give independent eigenvectors, as one sees by applying an automorphism distinguishing two terms of a shortest relation and subtracting a multiple of the relation. Hence every $n_p$ vanishes.

**Corollary.** Fix a degree bound and a constant $C$. Suppose that on one interval of mark indices we have

```math
 |S_j-P_N(j)|\le C
```

for a real polynomial $P_N$ of at most that degree. Then the interval has length $`o(N)`$, uniformly in the coefficients.

**Proof.** Otherwise restrict to intervals starting at $b_N$ with at least $`\eta N`$ steps for some fixed positive $\eta$. Write

```math
 F_N(t)=\frac{P_N(b_N+Nt)-P_N(b_N)}{N^2}.
```

At mesh points in $`[0,\eta]`$ the values are bounded since all gaps are at most $N$. Interpolating at a fixed number of mesh points converging to distinct limits bounds the coefficients. Pass to a subsequence with coefficientwise convergence to a polynomial $F$. Since $`a_{b_N+j}/N=F_N'(j/N)+O(1/N)`$ uniformly, $`0\le F'\le1`$ and $`F'(v)-F'(u)\ge v-u`$ for $`0\le u\lt v\le\eta`$, the last inequality by strict increase of the integer terms. In particular $`F''\ge1`$.

Restrict to a closed subinterval of positive length in $`(0,\eta)`$, and take $J$ to be its image under $`Q=F'`$ enlarged slightly on both ends within $`Q((0,\eta))`$. Write $g$ for the inverse and $`\kappa=Q'\circ g`$. All the corresponding normalized terms lie in $J$ for large $N$. Cut the terms into runs of $`\lfloor N^{1/3}\rfloor`$ consecutive indices and drop the final remainder. On each such run use the second-order Taylor polynomial of $P_N$ at the preceding mark. Its second derivative $\lambda_I$ satisfies (4) by uniform convergence of the rescaled derivatives and uniform continuity of $g$. As $`P_N'''=O(1/N)`$ throughout, the Taylor remainder is bounded, even on the full run. The marks differ from this quadratic by $`O(1)`$. Subtracting gives (1) with a constant independent of $H$. Section 2 forces total length $`o(N)`$, contradicting the fixed positive length after rescaling.

## 4. Scope and checks

The [earlier quadratic-run argument](https://github.com/1337isnot1337/solved-conjectures/blob/1b7c93161b34e5ab5e37e12999a94d2b76c878c1/research/erdos-357-distinct-consecutive-sums/quadratic-runs.md) uses multiplication tables and a common bounded denominator for the linear and quadratic coefficients. Section 1 permits real coefficients and uses the common second derivative to synchronize prime steps. The earlier setting is included by grouping slopes. Indeed on long runs with bounded error, the second derivatives are eventually positive by strict convexity. For any fixed slope cutoff, bounded-denominator second derivatives below it have finitely many possibilities. Runs with larger second derivative cover a proportion tending to zero with the reciprocal of the cutoff, by summing their increases in the $a_i$ and using the bounded endpoint errors in the first differences.

Condition (3) is substantive. For example $`\kappa(t)=t`$ gives $`w(x/p)/p=1/x`$ for every prime, so two distinct primes with overlapping scaled intervals violate (3). Nor does a bound on the average of $`a_{i+1}-a_i`$ give (1). In particular this proof does not apply to arbitrary monotone sequences.

[Source and literature screen](local-review.md) · [Finite tests](check_prime_windows.py). The 12 December 2026 refresh compared the exact question, the forum and proof-claim pages, recent work on convex Sidon sets and almost polynomial sequences, the fixed-period and one-deletion papers, both catalogues, issue and PR records, and indexed proof repositories and registries. This bounded search found no general solution or earlier occurrence of this obstruction. The Ulam PDF path returned 404. Credit for the distinct earlier results is in the [source record](https://github.com/1337isnot1337/solved-conjectures/blob/5484f9227927038f0d009c1e956a57f04992001e/research/erdos-357-distinct-consecutive-sums/sources.md) and [lower-bound review](lower-review.md).

Run `python3 -I -B check_prime_windows.py` here with assertions enabled. Exact rational arithmetic checks 8,788 triples of phases at prime powers, then constructs 4,891 pairs of equal sums across 1,000 rounded quadratics, with a collision for each. These are checks of the rounding and congruence steps. The asymptotic conclusions depend on the proof above.

Written by Cinna Davis with OpenAI Codex. No independent review, external refereeing or Lean verification is claimed.
