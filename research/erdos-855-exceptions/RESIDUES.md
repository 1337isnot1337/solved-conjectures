# What information on individual residue classes can prove about dense prime tuples

OpenAI Codex and Cinna Davis, 26 December 2026

This is a limitation on the inference from local distribution data in the translated-interval problem. The adversarial weights below are spread over a long period of integers. The construction gives no control on the support inside an interval of length $X$. In particular, it gives no prime tuples.

## 1. A sharp exponential scale below and at the logarithm

Let $X$ be large, $T=\log X$, $W=\sqrt{3X}$ and $P(W)=\prod_{p\le W}p$. Consider nonnegative finitely supported weights $a_n$ on positive integers of total mass $X$ satisfying, for **every** positive integer $d$ and every residue $u$,
```math
\left|\sum_{n\equiv u\pmod d}a_n-X/d\right|\le1. \tag{1}
```
Any interval of $X$ consecutive positive integers with unit weights meets this condition for integer $X$. Give an event probability $X^{-1}\sum_{n\text{ in event}}a_n$. Let $Z_H(n)$ count positions $1\le j\le H$ with $(n+j,P(W))=1$. For integer $n\in[X,2X]$ and $H\le X$, this is exactly the prime count.

Fix $B>0$. Uniformly for all sufficiently large $H\le B T$, the supremum over (1) satisfies
```math
\sup \Pr(Z_H>\pi(H))=\exp\left(-\Theta_B\left(\frac H{\log H}\left(1+\log^+\frac TH\right)\right)\right). \tag{2}
```
Here $\log^+x=\max(0,\log x)$. The lower bound still holds with exact equality to $X/d$ in (1) for all $d\le X^A$, for any fixed $A\ge2$, changing the constants. In particular at $H\asymp\log X$ the [upper bound on actual starts](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/POWER.md) has the best exponential order available from (1) alone for this survivor event. The strict inequality in (2) is intentional.

## 2. Fixed patterns and the factorial loss

For $K,C>0$ fixed, let $J$ be any admissible set of $k$ distinct offsets in $[1,X^C]$, $1\le k\le K T/\log T$. Let $\nu_p$ be the number of classes of $J$ modulo $p$ and let
```math
\mathfrak S(J)=\prod_p(1-\nu_p/p)(1-1/p)^{-k}.
```
Then, uniformly in this range,
```math
\sup_{(1)}\Pr((n+j,P(W))=1\text{ for every }j\in J)
=\exp(O_{C,K}(k))\ \mathfrak S(J)\,(k/T)^k. \tag{3}
```
The exponential notation gives upper and lower factors $e^{\pm C'k}$. Again the lower construction can have exact local data up to $X^A$, with constants in the exponential depending on $A,C,K$. By Stirling, this determines the factorial loss up to a constant to the power $k$ for residue-class information alone. Compare [James Maynard’s Question 7 in *Counting primes*](https://www.mathunion.org/fileadmin/IMU/Prizes/Fields/2022/jm.pdf#page=10). This does not give the optimal functions at fixed dimension, or a restriction on sieves with information about support, bilinear sums or correlations across translated prime indicators.

### A block of independent residue coordinates

On a finite product of residue spaces with the independent uniform law $\mu_1$, in each coordinate $p$ distinguish a forbidden set of proportion $\theta_p\le1/2$. Write $m=\sum_p\theta_p$. For an integer $d\ge1$ we construct a probability $\nu$ with all marginals on at most $d$ coordinates exactly unchanged, yet
```math
\nu(\text{avoid all})\ge \exp[-C d(1+\log^+(m/d))]. \tag{4}
```
When $m=0$ take the original law. When $d=0$ simply condition each coordinate on avoiding its forbidden set.

For the proof define $\mu_t$, $0\le t\le1$, to be the product law with each forbidden probability multiplied by $t$ and uniformity retained separately inside and outside the forbidden set. At zero this forces avoidance. Any fixed configuration of at most $d$ coordinates has probability polynomial in $t$ of degree at most $d$. Set
```math
\rho=\min(1/2,d/(2m)),\qquad
 t_i=1-\rho+i\rho/d \quad(0\le i\le d).
```
Let $c_i$ evaluate at zero the Lagrange cardinal polynomials for these nodes. Then
```math
\sum |c_i|\le (d/\rho)^d\sum_{i=0}^d \frac1{i!(d-i)!}\le(2e/\rho)^d .
```
The density of each $\mu_{t_i}$ relative to $\mu_1$ is bounded by $\prod_p(1+2\rho\theta_p)\le e^d$. Thus for $\eta=[2 e^d(2e/\rho)^d]^{-1}$,
```math
\nu=\mu_1+\eta\left(\mu_0-\sum_i c_i\mu_{t_i}\right) \tag{5}
```
is a probability. The signed correction has zero mass and zero projection on every set of at most $d$ coordinates. Moreover $\frac12\mu_1+\eta\mu_0\le\nu\le\frac32\mu_1+\eta\mu_0$, giving (4). For any specified values at $r\ge1$ coordinates in this block, the probability is at most $4^r$ times the independent probability, since each coordinate costs at most a factor two under $\mu_0$. This last estimate also holds for the $d=0$ choice.

This elementary interpolation argument works for unequal probabilities. Related questions for Bernoulli variables with common marginal and a single order of independence are treated by [Peled, Yadin and Yehudayoff](https://arxiv.org/pdf/0801.0059#page=1). Here the important extra condition is the product of the queried primes.

### Matching the level and controlling all remaining moduli

Put $V(v)=\prod_{p\le v}(1-\nu_p/p)$,
```math
z=\min(W,\exp(LT/k)),\qquad L=10(K+A+1).
```
Then $z\ge T^{10}$ for large $X$. Take the independent law on primes up to $z$. For $z<W$ split the higher primes at $z^{2^i}$ into disjoint blocks
```math
 z^{2^i}\lt p\le\min(W,z^{2^{i+1}}),\qquad i\ge0.
```
Apply (5) independently to each nonempty block with forbidden classes $-J\bmod p$ and
```math
d_i=\left\lfloor\frac{AT}{2^i\log z}\right\rfloor .
```
Every queried set of primes of product at most $X^A$ meets each block in at most $d_i$ coordinates. Its complete joint law is therefore uniform and independent. In block $i$, $m_i\le k\sum 1/p\ll k$ by Mertens, and $\theta_p\le k/p\le1/2$. For nonzero $d_i$ we have $d_i\asymp_{K,A} k2^{-i}$. Consequently
```math
\sum_{d_i\ge1} d_i(1+\log^+(m_i/d_i))\ll_{K,A} k\sum_{i\ge0} (1+i)2^{-i}\ll_{K,A} k .
```
Hence the all-surviving probability is at least $V(z)e^{-O_{K,A}(k)}$.

For clarity this gives actual weights satisfying (1), including at moduli beyond the matched level. Put $Q=P(W)$ and identify the joint law with a law modulo $Q$ by the Chinese remainder theorem. For $g\mid Q$, each class probability is $1/g$ for $g\le X^A$ and at most $g^{-1/2}$ for every $g$. Indeed only primes exceeding $z\ge16$ incur the factors four from (5). Lift uniformly to $1\le n\le N$ where $`N=Q\mathop{\mathrm{lcm}}(1,2,\ldots,\lfloor X^A\rfloor)`$, and multiply probabilities by $X$. For $d\le X^A$ the law is exactly uniform since $[d,Q]\mid N$ and the projection modulo $g=(d,Q)$ is uniform. For $d>X^A$, if $g>X^A$ the class probability is at most $g^{-1/2}\le1/X$. If $g\le X^A$, only the compatible classes modulo $Q$ can contribute and the fraction in each is at most $g/d+Q/N$, by counting in a progression of length $N/Q$. The total is at most $1/d+Q/N\le1/X$ for large $X$. Therefore (1) holds, and the individual weights are also at most one.

### Comparison with the singular series

For $p>z$, expansion gives
```math
\log((1-\nu_p/p)(1-1/p)^{-k})=(k-\nu_p)/p+O(k^2/p^2).
```
The deficit $k-\nu_p$ is at most the number of coinciding pairs. Each nonzero difference has $O_C(T/\log z)$ prime divisors above $z$. Thus the absolute total over $p>z$ is $O_C(k^2 T/z)=o(1)$. By Mertens and $\log z\asymp_{K,A} T/k$,
```math
 V(z)=\mathfrak S(J)(k/T)^k\exp(O_{C,K,A}(k)).
```
This proves the lower half of (3).

For the upper half use the Selberg square from (7) of the accompanying proof with $U=X^{1/10}$ and $z_0=\exp(T/(40k))$. Its main term in probability units is at most $2V(z_0)$ and the error is at most $X^{-3/5}$ by (1). Here $z_0\to\infty$ uniformly and $z_0\le W$. We have
```math
\log(V(z_0)/V(z))\ll_{K,A} k.
```
For the omitted primes up to $2k$ use $1-\nu_p/p\ge1/p$ and $\sum_{p\le2k}\log p=O(k)$. For the rest use $-\log(1-\nu_p/p)\le 2k/p$ and the bounded ratio of $\log z$ and $\log z_0$. The error is negligible since $V(z)\ge\exp(-O_{K,A}(k(1+\log(T/k))))=X^{-o(1)}$, by splitting at $2k$ and using Mertens again. For (3) without the extra exactness requirement take $A=2$.

## 3. Overfull patterns

For every sufficiently large $H$, [Hensley and Richards](https://matwbn.icm.edu.pl/ksiazki/aa/aa25/aa2548.pdf#page=2) give an admissible $J\subseteq[1,H]$ of size $k=\pi(H)+1$ by taking a subset if necessary. Their statement about admissibility is unconditional. In the range $H\le BT$, $k\asymp H/\log H$ and $k\le K T/\log T$ for a fixed $K=K(B)$. For this pattern
```math
\log V(z)\ge -O(k)-2k\sum_{2k\lt p\le z}1/p
\ge -O_{A,B}(k(1+\log^+(T/H))),
```
using $\log z/\log(2k)\ll_{A,B} T/H$ and $\sum_{p\le 2k}\log p=O(k)$. The construction proves the lower bound of (2).

For the upper bound use (7)–(8) at order $r=\lfloor c_B H/\log H\rfloor$ in [the moving-interval proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-855-exceptions/POWER.md). The tuple argument used only (1) and survival at primes up to $\exp(T/(40r))\le W$. Take $c_B$ sufficiently small that this last cutoff exceeds $H$ and the bracket $C r\log H/T$ is $\le e^{-2}\min(1,H/T)$. The same proof applies to $Z_H$ in place of the count of primes, giving (2).

All bounds concern abstract information about one residue class at a time, in fact with exact simultaneous marginals of every product up to the stated level. They do not exclude an argument exploiting support in a short block. The upper result (B) of the main proof above the logarithmic scale demonstrates that centered tests can improve the uncentered tuple bound there. The two statements are compatible at the logarithmic transition.
