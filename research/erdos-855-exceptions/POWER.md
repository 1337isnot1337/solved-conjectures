# How often can a moving interval contain as many primes as an initial interval?

OpenAI Codex and Cinna Davis, 26 December 2026

A long interval that violates prime-counting subadditivity must contain an unusually large number of primes. We bound the number of integers that lie anywhere between its endpoints. We count ties as well as violations. The [pointwise question](https://www.erdosproblems.com/855) remains open.

## The estimates

Let $X$ be a sufficiently large integer. Use natural logarithms and let $\pi(x)$ count the primes at most $x$. Write $T=\log X$. For integers $X\le m\le 2X$ consider **any** interval $(v,v+h]$ with integer endpoints,
```math
v\le m\le v+h,\qquad Y\le h\le v,\qquad
\pi(v+h)-\pi(v)\ge\pi(h).
```
Write $E(X,Y)$ for the number of such $m$, each counted once. Equality in the prime count is included. For all real $Y$ between a sufficiently large absolute constant and $2X$, we prove the unconditional estimate
```math
E(X,Y)\ll X\exp\left(-c\frac{\min(Y,T)}{\log Y}\left(1+|\log(Y/T)|\right)\right) . \tag{A}
```
Here $c>0$ is absolute. In particular, for each fixed $\epsilon>0$ and **all** $h\ge (\log X)^{1+\epsilon}$ simultaneously, only $O_\epsilon(X^{1-\delta_\epsilon})$ anchors are exceptional, for some $\delta_\epsilon>0$. Starting at $\log X$ the relative bound is $O(\exp(-c\log X/\log\log X))$. At $\sqrt{\log X}$ it recovers the earlier stretched-exponential estimate for unweighted anchors. The bound allows isolated exceptions.

The short-interval theorem used here may be useful separately. Fix $\alpha>0$. Let $H,k$ be positive integers and put $M=H/\log H$. For large $H$, $H\le X^{c_0(\alpha)}$, and any block of $X$ consecutive integer starts greater than $\sqrt X$, the proportion with at least $\alpha M$ primes in the next $H$ positions is
```math
\ll_\alpha (C_\alpha k/M)^k+X^{-1/2},
\qquad 1\le k\le c_0(\alpha)\min(M,T/\log H). \tag{B}
```
We also prove (B) for the event that at least $\alpha M$ positions simultaneously have $w_j=1$ and $N_j=0$ with the weights and counts defined in Sections 1 and 2. Each such position counts once. In particular, the argument makes no assumption on the frequency of fixed prime tuples.

## 1. A small-prime weight with uniform mass and energy

Set $R=H^{1/8}$,
```math
w_j=\left(\sum_{d\mid n+j,\ d\le R}\mu(d)\frac{\log(R/d)}{\log R}\right)^2,\quad 1\le j\le H .
```
These weights are nonnegative and equal one at primes exceeding $R$. Uniformly in the integer start, or even in arbitrary residues of $n$ modulo the primes up to $R$, we have
```math
\sum_j w_j\le C_0 M,\qquad \sum_j w_j^2\le C_0 M. \tag{1}
```
Indeed, the complete-period means of the square and fourth power of the unnormalized truncated divisor sum are respectively $\sim\log R$ and $\sim (3/4)\log^3 R$ by [Goldston and Yıldırım, Theorem 1.1](https://arxiv.org/pdf/math/0209102#page=2) with a single shift equal to zero. To obtain the period means send the averaging length to infinity for each $R$ before letting $R$ grow. In a translate of length $H$ each normalized expansion has total counting error at most $R^2$ or $R^4$ by counting one congruence per divisor list, with coefficient of absolute value at most one. These errors are $o(M)$. The Chinese remainder theorem gives the assertion for arbitrary residues. This uses the same fourth moment as the [previous variance bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/MOMENTS.md).

## 2. A second sieve on primes larger than the interval

Initially work on the complete joint period, so residues of $n$ are independent and uniform. Condition on the small primes in (1). For a fixed sufficiently large $D>6$ let
```math
\mathcal P=\{p\text{ prime}:H^6\lt p\le H^D\},\quad
\lambda=\sum_{p\in\mathcal P}1/p,\quad
N_j=\sum_{p\in\mathcal P}1_{p\mid n+j}.
```
By Mertens, $\lambda=\log(D/6)+o(1)$. Use the centered quadratic
```math
f(u)=(1-u/\lambda)^2-b,\qquad
 b=\lambda^{-2}\sum_{p\in\mathcal P}(1/p)(1-1/p).
```
Thus $0\le b\le 1/\lambda$, $\mathbb E f(N_j)=0$ and $f(u)\ge-b$. Fix $D$ so that $bC_0\le\alpha/8$ and $b\le1/8$ eventually. No optimization of this large fixed constant is needed.

For $J\subseteq[1,H]$ and $`a_j\in\{1,2\}`$ put $`s=\#\{j:a_j=1\}`$. Then
```math
\left|\mathbb E\prod_{j\in J} f(N_j)^{a_j}\right|
\le C^{|J|}H^{-s}. \tag{2}
```
All expectations in this section are conditional as above. The point is to keep positions distinct in the polynomial, so only exponents one and two occur, even for very large $|J|$.

For a proof, $p>H$ can hit at most one position. Thus the joint generating function is
```math
\mathbb E\prod_{j\in J}(1+z_j)^{N_j}
=\prod_{p\in\mathcal P}(1+\textstyle\sum_j z_j/p)
=G(z)\prod_{j\in J}g(z_j),\quad
g(z)=\prod_{p\in\mathcal P}(1+z/p).
```
On $|z_j|\le H$, the quotient $G$ is analytic, and expanding the logarithms about one cancels the linear terms. There
```math
|\log G|\ll H^4\sum_{p>H^6}p^{-2}\ll H^{-2}.
```
Consequently $|[z^\nu]G|\le2H^{-|\nu|}$ by Cauchy. To take the expectation of a polynomial $P(N_j)=\sum_{i=0}^4 c_i\binom{N_j}{i}$ apply $\sum_i c_i[z_j^i]$ in that variable. Here $P=f$ or $f^2$, so the coefficients are bounded in terms of $D$ alone. Each such functional applied to $z^a g(z)$ is bounded uniformly since $[z^i]g\le\lambda^i/i!$, and vanishes for $a>4$. With $P=f$ it also vanishes for $a=0$ by centering. Hence at most $5^{|J|}$ terms of $G$ matter, each of total degree at least $s$. This proves (2), including all cross-position dependence.

## 3. A nonnegative test of growing degree

Use $x_j=w_j f(N_j)$. Write $e_r(x_S)$ for the elementary symmetric sum of degree $r$ over $S$ and $e_0=1$. For $k\le c_1 M$ define
```math
Z_k=\sum_{\ell=0}^k\ \sum_{|B|=\ell}
 \left(\prod_{j\in B} w_j^2\right)
 e_{k-\ell}(x_{[1,H]\setminus B})^2. \tag{3}
```
The deletion terms handle large negative entries without bounding the maximum divisor sum.

**Complete-period upper bound.** For any fixed $S$ and $0\le r\le k$ we have
```math
\mathbb E e_r(x_S)^2\le C^r M^r/r!.
```
Indeed, expand the square over $I,J$ of size $r$ with $t=|I\setminus J|=|J\setminus I|$. In (2) there are $2t$ singleton positions. Summing absolute bounds, dropping disjointness after applying (2), gives at most
```math
C^{2r}\sum_{t=0}^r
 \frac{(C_0M)^{r-t}}{(r-t)!}
 \frac{(C_0M/H)^{2t}}{(t!)^2}
\le C_2^r M^r/r!.
```
For example, use $M/H\le1$ and $r!/(r-t)!\le M^t$. Summing the deletion weights in (3) with (1) gives
```math
\mathbb E Z_k\le C_3^k M^k/k! . \tag{4}
```
This holds conditionally for every small-prime history and hence unconditionally.

**Deterministic lower bound.** It suffices that at least $\alpha M$ positions have $w_j=1$ and $N_j=0$. This holds on the prime event in (B) if $H^D<\sqrt X$. Choose $`B=\{j:w_j>\eta M/k\}`$ with $\eta>0$ sufficiently small in terms of $\alpha,C_0$. For $c_1$ sufficiently small the threshold exceeds one and $\ell=|B|\le C_0 k^2/(\eta^2 M)\le k/2$ by (1). The retained entries dominate coordinatewise a vector $y$ equal to $1-b$ at all the witness positions and $-bw_j$ elsewhere. Even after deleting at most $k$ further coordinates, the resulting vector satisfies
```math
p_1=\sum y_j\ge a M,\qquad p_2=\sum y_j^2\le C_0 M,
\qquad \max|y_j|\le\eta M/k,\qquad a=\alpha/2.
```
Here the witnesses carry weight one, and the sum lost by the additional deletions is at most $k$. For each such vector, $e_r\ge(aM/(2r))e_{r-1}>0$ for $1\le r\le k$. Indeed Newton's identity gives
```math
r e_r=p_1 e_{r-1}+\sum_{i=2}^r(-1)^{i-1}p_i e_{r-i}.
```
Using the earlier ratios, the absolute error divided by $e_{r-1}$ is at most
```math
 C_0 M\frac{2k}{aM}\sum_{i\ge2}(2\eta/a)^{i-2}\le aM/2
```
after first choosing $2\eta/a<1/2$ and then reducing $c_1$. The initial step is immediate. Expanding the elementary symmetric polynomial at $y$ in the nonnegative increments $x-y$, each coefficient is a lower symmetric sum after at most $k$ deletions and is nonnegative. Consequently the term for this $B$ gives
```math
 Z_k\ge (\eta M/k)^{2\ell}
 \left(\frac{(aM/2)^{k-\ell}}{(k-\ell)!}\right)^2
 \ge(c_2 M/k)^{2k}. \tag{5}
```
This argument addresses two possible obstructions. The untruncated powers of $N_j$ at a single position would have large moments. Also a signed symmetric polynomial need not increase in its coordinates without control of the lower symmetric sums.

## 4. From periodic estimates to genuine translates

Expand (3) as a signed sum of products of divisibility indicators. Every monomial cuts out either no residue or one residue modulo the least common multiple of its moduli, so its sum over any $X$ consecutive starts equals $X$ times its period mean up to an absolute error of one. The absolute coefficient mass is at most $H^{C_4 k}$ for a constant depending only on $D$. In detail, each $w_j$ has mass at most $R^2$, each $f(N_j)$ at most $O_D(H^{2D})$, and each term has $2k$ weight factors and at most $2k$ quadratic factors. There are at most $(k+1)H^{2k}$ choices of index lists. Thus
```math
\sum_n Z_k(n)\le X C_3^k M^k/k!+H^{C_4 k}.
```
Choose $c_0$ small enough that $H^D<\sqrt X$, $C_4 k\log H\le T/2$, $k\le c_1M$ and $c_2M/k\ge1$. Divide by (5) and use $k!\ge(k/e)^k$ to get (B). The period can be much larger than $X$. Only the individual congruence errors are transferred.

For $H\ge T$ choose $k=\lfloor c_3 T/\log H\rfloor$ with $c_3$ small enough that $C_\alpha c_3<e^{-2}$. For $H\le X^{c_4}$ with a further fixed reduction $c_4<c_3/2$, this yields the relative upper bound
```math
\ll \exp\left(-c\frac{T}{\log H}(1+\log(H/T))\right). \tag{6}
```
This is a fixed power saving even for $H=T^{1+\epsilon}$.

## 5. All lengths and moving intervals

For $H\le T$ the complementary argument is a growing tuple sieve. We include the details to pin down the switch at $T$. For $r=\lfloor c_5 H/\log H\rfloor$, $c_5>0$ sufficiently small, let $U=X^{1/10}$ and $z=U^{1/(4r)}$. Then $z\ge H$ and $r\le\alpha M/2$. For an $r$-set $A$ of positions write $g(p)=|A\bmod p|/p$ and
```math
S_z(A)=\prod_{p\le z}(1-g(p))(1-1/p)^{-r}.
```
On a block as in (B) the number of starts prime at every position in $A$ is
```math
\ll X S_z(A)(C r/T)^r+X^{2/5}. \tag{7}
```
This is the tuple bound in the [earlier moments proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/MOMENTS.md). To recall the argument, a fully forbidden modulus makes the count zero. Otherwise extend $g$ and $b_p=g(p)/(1-g(p))$ multiplicatively on divisors of $P=\prod_{p\le z}p$, writing $b_d$ for the product. For $G=\sum_{d\mid P,d\le U}b_d$, the Selberg square with coefficients
```math
\lambda_d=\frac{\mu(d)}G\prod_{p\mid d}(1+b_p)
 \sum_{m\mid P,\ (m,d)=1,\ m\le U/d}b_m\quad (d\mid P,\ d\le U)
```
has $\lambda_1=1$, $|\lambda_d|\le1$ by expansion, and $\sum_{d,e}\lambda_d\lambda_e g([d,e])=1/G$. For the identity, invert to get $\sum_{d:\ell\mid d}\lambda_d g(d)=\mu(\ell)b_\ell/G$ for $\ell\mid P$, $\ell\le U$, then use $g([d,e])=g(d)g(e)\sum_{\ell\mid(d,e)}1/b_\ell$. Apply the square to divisors for which all component primes forbid the start. Each pair of divisors costs at most $[d,e]\le U^2$ in counting error. Under weights proportional to $b_d$ on all divisors, the expected $\log d$ is $\sum g(p)\log p\le 2r\log z=\frac12\log U$ by the prime number theorem. Thus $G\ge\frac12\prod(1-g(p))^{-1}$, giving (7) by Mertens.

For $p>H$ the factor in $S_z$ is at most one since all positions are distinct modulo $p$. At cutoff $H$ let $N$ count positions surviving independent uniform forbidden residues. With $V=\prod_{p\le H}(1-1/p)$, counting subsets gives
```math
\sum_{|A|=r}S_z(A)\le V^{-r}\mathbb E\binom Nr\le (CH)^r/r!.
```
Indeed each survivor has $w_j=1$ in the corresponding CRT translate, so $N\le C_0 M$ by (1). Divide the sum of (7) by at least $(\alpha M/2)^r/r!$ witnessed subsets. The relative upper bound becomes
```math
\ll (C_\alpha r\log H/T)^r+X^{-3/5}(C_\alpha\log H)^r
\ll \exp\left(-c\frac H{\log H}(1+\log(T/H))\right). \tag{8}
```
Take $c_5$ small depending only on $\alpha$. In the second term $r\log(C_\alpha\log H)=o(T)$ uniformly for $H\le T$. The estimate uses an upper bound at every order of the type in [Patel, Proposition 52](https://zenodo.org/records/21913379/files/singular-series-preprint-v1.0.pdf#page=51). It needs no mean-one estimate at growing order.

For the moving problem take $\alpha=1/6$ and fix $0<\beta<\min(c_4/2,0.01)$. If $Y\le h\le X^\beta$, use dyadic bands $B\le h<2B$ starting at $Y$ and test the containing interval $(m-\lceil2B\rceil,m+\lceil2B\rceil]$, of length $H=2\lceil2B\rceil$. It contains at least $\alpha H/\log H$ primes for large $Y$. For a fixed band the starts form a block, with an extra endpoint if needed. Equations (6) and (8) apply. Write $F(Y)$ for the positive exponent in (A) without $c$. It is increasing for $Y\ge T$, increasing for $e^3\le Y\le T/e$, and comparable to $T/\log T$ throughout $[T/e,T]$. Thus $F(H)\gg F(Y)$ for $H\ge Y$ in the range used. The $O(T)$ bands cost only a decrease in $c$ for $Y$ sufficiently large, since $F(Y)/\log T$ can be made uniformly large by increasing the absolute lower cutoff for $Y$.

For completeness, all remaining lengths together cost $O(X^{1-\delta})$ for an absolute $\delta>0$. This suffices since $F(Y)\ll T$ throughout. We split the remaining range at two fixed powers of $X$.

### Intermediate and large intervals

For $X^\beta\le h\le X^{0.20}$ take $R=X^{0.22}$ in the normalized weight $w(n)$ used in (1), and let $A$ be its period mean, so $A=(1+o(1))/\log R$. For any test length $H$, expand $w(n)=\sum_{d\mid n}c_d$ with squarefree $d\le R^2$, $|c_d|\le3^{\omega(d)}$ and $\sum|c_d|\le R^2$. Here $\omega$ counts distinct prime factors. The complete-period variance of $\sum_{j=1}^H w(n+j)$ is at most
```math
 H\sum_{d,e}\frac{|c_dc_e|}{[d,e]}\le H\prod_{p\le R}(1+15/p)\ll H T^{15}.
```
Indeed with $g=(d,e)$, the number of pairs of offsets equal modulo $g$ exceeds $H^2/g$ by $r(1-r/g)\le H$, $r=H\bmod g$. Divide this excess by $[d,e]$ for the covariance sum. Passing to any block of $X$ starts adds $O(H^2 R^4)$ to the unnormalized sum of squared centered deviations by the congruence count, including the constant and linear terms. For bands $B\le h<1.01 B$, take starts $m-j\lfloor0.01B\rfloor$, $0\le j\le 200$, and $H=\lceil1.03B\rceil$. One start is at or just below $v$ by at most $0.01B$, so this test covers the interval. Its excess above $HA$ is $\gg B/T$ since $1/0.20>1.03/0.22$. The number of anchors per band is $O(XT^{17}/B+T^2 X^{0.88})$ by the variance estimate. Summing $O(T)$ bands gives the claimed saving.

For $X^{0.20}\le h\le X^{0.57}$ take a fixed $f=1/6+\Delta<0.19$ with $\Delta>0$ sufficiently small. By [Bazzanella and Perelli, Theorem 2(i)](https://iris.polito.it/retrieve/handle/11583/1397856/44327#page=6), as stated in [Gafni and Tao, Definition 1.1 and Lemma 1.1(i)](https://arxiv.org/pdf/2505.24017v1#page=4), the set of $u\in[X/2,3X]$ with $\psi(u+u^f)-\psi(u)\ge1.2u^f$ has measure $O(X^{1-\delta_1})$ for some $\delta_1>0$. Here $\psi$ is the Chebyshev function. In each chosen interval discard the first $(3X)^f$ positions. Every remaining prime $p$ contributes $\log p$ throughout $p-v^f\le u<p$. Thus the integral of the increment on $[v,v+h]$ is at least $(1/0.57-o(1))hv^f$. Since the increment is $O(v^f T)$ and $u^f=(1+o(1))v^f$ there, the exceptional set has measure $\gg h/T$ in this interval. Select one interval per anchor and group by $B\le h<2B$. Each exceptional $u$ is charged at most $4B+1$ times as $|m-u|\le 2B$. Integration and summation over the bands give $O(T^2 X^{1-\delta_1})$ anchors.

For $h\ge X^{0.57}$, $h\le v$ implies $X/2\le v\le 2X$. Partition the interval into pieces of length $\lfloor X^{0.568}\rfloor$ and one shorter remainder. [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2), applied to each full piece, and the trivial bound on the remainder give at most $h/\log v+o(h/T^2)$ primes. The two-term prime number theorem and $h\le v$ give $\pi(h)\ge h/\log v+(1+o(1))h/\log^2 v$. No such intervals remain. This completes (A).

## Fractional moments

The earlier fractional moment conclusion can also be retained with (A)'s improved exponential decay. For $0\le s<3/10$ let $J$ be the maximum qualifying $h$ per anchor with $h\ge Y$, or zero. Then
```math
\sum_{m:J(m)>0} J(m)^s\ll_s X\exp(-c_s F(Y)). \tag{9}
```
For the range above any fixed $X^{\beta'}$, $\beta'>0$, the earlier proof of the intermediate and zero-density ranges gives a power saving depending on $s,\beta'$ by its geometric sums and positive finite margins. See [the proof of the moment estimate](https://github.com/1337isnot1337/solved-conjectures/blob/8da69beb01cf2ab1b83c1eb71a0f91fdbc365908/research/erdos-855-exceptions/MOMENTS.md). Below $X^{\beta'}$ the factor $H^s$ in each band can be absorbed in (6) and (8) by reducing the constant. Indeed $F(H)/\log H\to\infty$ uniformly from sufficiently large fixed $H$ through $T^2$ as $T\to\infty$ (split at $\sqrt T$), and $F(H)\ge T/2$ above $T^2$. Choose $\beta'$ sufficiently small depending on the constants of (6). The preceding unweighted proof of (A) is independent of that citation.


See the [comparison with earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/POWER-REVIEW.md) and the [limitation of residue-class data](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/RESIDUES.md).
