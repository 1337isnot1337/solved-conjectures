# An unbounded loss of digit choices in a hypothetical exceptional row

**Partial theorem for [Erdős 700(iii)](https://www.erdosproblems.com/700), [issue #1450](https://github.com/1337isnot1337/solved-conjectures/issues/1450).** Write $`d_{p,j}`$ for digit $j$ of $n$ in base $p$, starting at position zero. Put

```math
D(n)=\max_{1\lt k\le n/2}\frac{n}{\gcd(n,\binom nk)},
\qquad
F_p(a,B)=\prod_{j=a}^{a+B-1}\frac{p}{1+d_{p,j}}.
```

The reciprocal of $`F_p(a,B)`$ is the fraction of strings on that block allowed by Lucas's digit inequalities. The [previous simultaneous-index theorem](digits.md) required a lower bound for every digit separately, with an exponent depending on the starting position. We obtain a bound on their product with a loss exponent independent of that position.

**Consequence.** Fix $`A\ge1`$, $`C>0`$ and any $`K>0`$. There is a fixed $`J=J(A,K)`$ such that every sufficiently large composite $n$ with $`D(n)\le C(\log n)^A`$ satisfies

```math
\prod_{j=1}^J(1+d_{p,j})\lt p^{J-K}
```

for all but $`O_{A,C,K}(\sqrt{\log n})`$ prime divisors $p$ of $n$. Those omitted primes account for at most $`O_{A,C,K}(\sqrt{\log n}\log\log n)`$ of the sum $`\sum_{p\mid n}v_p(n)\log p=\log n`$.

The loss $K$ can be prescribed before choosing the fixed prefix length. There is no assertion that $K$ can be taken proportional to $J$. Nor do we show that such exceptional $n$ cannot exist.

## Simultaneous indices

Fix integers $`t\ge2`$, $`a\ge1`$ and reals $`0\lt\eta\lt1`$, $`0\lt\lambda\lt\eta/t`$. For all sufficiently large fixed integers $B$, the following holds as $P$ tends to infinity. Let $S$ consist of at least $`P^\eta`$ distinct prime divisors of $n$ in $`[P,2P]`$ satisfying

```math
F_p(a,B)\le P^\lambda.
```

For a proportion $`1-o(1)`$ of the ordered distinct $t$-tuples from $S$ there is one integer $k$ with

```math
1\lt k\le \min(n/2,P^{a+B}),
\qquad p_i\nmid\binom nk\quad(1\le i\le t).
```

In fact for each such tuple there are $`\gg P^{B-a(t-1)-t\lambda}`$ different choices for $k$. We give the two estimates needed for the proof.

### A uniform separation estimate

Put $`T=a(t-1)`$. Given $`0\lt\sigma\lt1`$, let $B$ be sufficiently large in terms of $`a,T,\sigma`$. Suppose $`P^T\le A_0\le(2P)^T`$ is an integer, $`|C_0|\le P^{T-a}`$ is real and the integer vector $`(c_1,\ldots,c_{B-1})`$ is nonzero with entries of absolute value at most $`P^{1/2}`$. Uniformly for $`1\le V\le P`$, the number of integers $`x\in[P,2P]`$ satisfying

```math
\left\|C_0 x^a+A_0\sum_{j=1}^{B-1}c_j x^{-j}\right\|_{\mathbb R/\mathbb Z}
 \le V P^{T-B}
```

is $`O(P^\sigma V)`$.

Here are the changes to the [Laurent separation proof](separation.md). Use intervals of length at most $`P^{1-\sigma/2}`$ in part 1 and take $d$ large enough that $`(\sigma/2)\binom{s}{2}>W+2`$ in its notation. Parts 1 and 2 use only the coefficient bound $`P^{1/2}`$ and an upper bound on the tolerance. Use $`\tau\le P^{T-B+1}`$ in the determinant and interpolation bounds, increasing $B$ by two if necessary. In particular the scaled determinant error is $`O(P^{W+T-B+1})`$ before rounding to an integer, and the interpolation error is $`O(P^{2K_0+H+T-B+1})`$ for $`K_0`$ interpolation points. The same argument therefore gives on each factor with enough points a rational $`\alpha`$ of denominator at most $`P^H`$ with $`|C_0-\alpha|\le P^{-J_0}`$. Use the original part 3 choices $`L=4(H+T+a+2)`$, $`J_0=4(L+H+T+a+2)`$ and choose $B$ after all interpolation constants, with $`B>2J_0`$.

If the first nonzero index $`j_0`$ exceeds $L$, the derivative argument in part 3 gives an interval of length $`O(VP^{j_0+1-B})=O(V)`$. The relative contribution of the later terms to the derivative is $`O_{a,B}(P^{-1/2})`$.

For $`j_0\le L`$ the original maximal-minor height bound is too large. Instead choose an integer polynomial $Q$ of degree at most $`2L`$ and height $`O_L(P^{1/2})`$ annihilating the first $L$ negative powers in $`Q(x)\sum c_jx^{-j}`$. Indeed, try all coefficient vectors in $`\{0,\ldots,H_0\}^{2L+1}`$ with $`H_0=\lceil 4(2L+1)P^{1/2}\rceil`$. Each of the $L$ output coefficients has at most $`2(2L+1)H_0 P^{1/2}+1\le(H_0+1)^2`$ values. Subtract two vectors with identical outputs. The resulting $Q$ is nonzero, and its product with the Laurent sum has polynomial part $`U\ne0`$ of degree $`\deg Q-j_0\lt\deg Q`$ by the leading term.

For the nearest integer $m$ in the separation proof we now have

```math
\left|(m-\alpha x^a)Q(x)-A_0 U(x)\right|
 \ll P^{2L+1/2}(P^{T-B+1}+P^{a-J_0})+P^{T-L}
 \lt P^{-H}.
```

Thus the expression vanishes. The same reduced-denominator resultant argument as in part 3 gives $`P^{o(1)}`$ points on the factor, plus at most $`2L`$ roots of $Q$. Summing over boundedly many factors per interval and $`O(P^{\sigma/2})`$ intervals proves the estimate. All implied constants here can depend on $`a,T,\sigma,B`$.

### A box estimate with a single dual obstruction

Given $`\theta\in\mathbb R^d`$, $`0\lt w_r\le1`$ and sufficiently large $H$, consider integers

```math
0\lt h\lt H,\qquad 0\lt\{h\theta_r\}\lt w_r\quad(1\le r\le d).
```

There are $`\gg_d H\prod_r w_r`$ such integers unless there is some nonzero $`c\in\mathbb Z^d`$ with

```math
|c_r|\le C_d/w_r,\qquad
\|c\cdot\theta\|_{\mathbb R/\mathbb Z}\le C_d/H.
```

For completeness take a smooth nonnegative function bounded by one, supported inside the open unit cube of dimension $`d+1`$, with positive integral. Apply Poisson summation to this function on the lattice of points

```math
\left(h/H,\big((h\theta_r-m_r)/w_r\big)_r\right),
\qquad (h,m)\in\mathbb Z^{1+d}.
```

Its covolume is $`1/(H\prod_r w_r)`$ and the dual points are $`(H(l-c\cdot\theta),(w_r c_r)_r)`$ with $`(l,c)\in\mathbb Z^{1+d}`$. Without the displayed obstruction, and with $`H>C_d`$, distinct dual points are more than $`C_d`$ apart in the maximum norm. The shell from $`j C_d`$ to $`(j+1)C_d`$ contains $`O_d((j+2)^{d+1})`$ points by disjoint cubes. Rapid decay of the Fourier transform makes the sum of the absolute values over nonzero points less than half the integral for a sufficiently large $`C_d`$. This proves the lower bound since each $h$ in the support admits just one $m$.

## Proof of the simultaneous-index theorem

For a tuple set $`M=\prod_i p_i^a`$, $`U_i=M/p_i^a`$ and

```math
w_{ij}=\frac{1+d_{p_i,a+j-1}}{p_i}\quad(1\le j\le B),
\qquad
\theta_{ij}=U_i/p_i^j\quad(1\le j\lt B).
```

Take $`H=2^{-at-3}P^{B-T}\min_i w_{iB}`$. Since $`\lambda\lt 1/2`$ we have $`H\to\infty`$. Apply the box estimate to the $`t(B-1)`$ internal coordinates. A returned $h$ gives $`k=hM\le P^{a+B}`$ for large $P$. In base $`p_i`$ the first $a$ digits of $k$ vanish. For $`1\le j\lt B`$ the digit at position $`j-1`$ of $`hU_i`$ is $`\lfloor p_i\{h\theta_{ij}\}\rfloor\le d_{p_i,a+j-1}`$. Also $`hU_i\lt p_i^B w_{iB}`$, which controls the last digit and makes all higher ones zero. Since $`n\ge P^{|S|}`$, these are legal indices. Lucas's theorem applies simultaneously. The lower bound for their number follows from

```math
H\prod_{i=1}^t\prod_{j=1}^{B-1} w_{ij}
 \gg P^{B-T}\prod_{i=1}^t\prod_{j=1}^B w_{ij}
 \ge P^{B-T-t\lambda},
```

since the minimum of the last widths is at least their product.

It remains to count the tuples with a dual obstruction. Round each reciprocal width up to a power of two $`b_{ij}`$. There are $`O((1+\log P)^{tB})`$ profiles, and in each,

```math
\prod_{i,j} b_{ij}\le 2^{tB}P^{t\lambda}.
```

For a fixed profile there are $`O(\prod_{i=1}^t\prod_{j=1}^{B-1} b_{ij})`$ possible vectors. Choose a nonzero row $l$ and fix all primes besides $`x=p_l`$. As in the [frequency calculation](digits.md), the dot product equals

```math
 C_0x^a+A_0\sum_{j=1}^{B-1}c_{lj}x^{-j},\qquad
 A_0=\prod_{i\ne l}p_i^a,\qquad
 C_0=\sum_{i\ne l}\left(\prod_{h\ne i,l}p_h^a\right)
       \sum_{j=1}^{B-1}c_{ij}p_i^{-j}.
```

The coefficients are $`O(P^\lambda)\le P^{1/2}`$ for large $P$ and $`|C_0|\ll P^{T-a-1+\lambda}\le P^{T-a}`$. Take $`0\lt\sigma\lt\eta-t\lambda`$. The separation estimate applies with $V$ a sufficiently large constant times $`\max_i b_{iB}`$, at most $P$ for large $P$. Thus the number of offending tuples for this profile is

```math
\ll |S|^{t-1}P^\sigma
 \left(\max_i b_{iB}\right)\prod_{i=1}^t\prod_{j=1}^{B-1} b_{ij}
 \ll |S|^{t-1}P^{\sigma+t\lambda}.
```

Summing over profiles gives $`o(|S|^t)`$, as required. In particular we used the arithmetic of the varying prime bases. The product of the sizes of a few fixed digit sets alone does not guarantee any common interior index.

## Deduction for exceptional integers

Write $`L=\log n`$. By the [single-component bound](digits.md#necessary-small-digits-on-a-putative-exceptional-sequence) we can assume $n$ is not a prime power and each exact prime power in it is at most $`C L^A`$. Fix $`t>2A`$, $`\eta=1/(2A)`$ and $`\lambda=\eta/(2t)`$. Starting at $`a_1=1`$, take $m$ successive blocks of sufficiently large fixed lengths $`B_i`$ with $`a_{i+1}=a_i+B_i`$ and $`m\lambda>K`$. Set $`J=\sum_i B_i`$. The choice of $\lambda$ works at every start.

In any dyadic interval $`[P,2P)`$ with $`P\ge\sqrt L/2`$, fewer than $`P^\eta`$ prime divisors can meet the product hypothesis on any one prescribed block. Otherwise the theorem gives $`D(n)\ge P^t>C L^A`$ for large $n$. Summing this exception bound over the fixed blocks and dyadic scales through $`C L^A`$ gives $`O_{A,C,K}(\sqrt L)`$, including primes below $`\sqrt L`$ by direct counting. On every remaining prime the product of all block losses exceeds $`P^{m\lambda}>p^K`$. This proves both claims.

## Status and scope

The problem is the last question after (9) on [p. 99 of Erdős and Szekeres](https://static.renyi.hu/~p_erdos/1978-46.pdf#page=3). The [original audit](audit.md) covers the previous result. On 12 December 2026 I checked the source, the problem page and discussion, [the Nanocodex ledger](https://github.com/gakonst/nanocodex-erdos700/blob/main/map/part-3.md), aiXiv and other sources recorded in [the claim](https://github.com/1337isnot1337/solved-conjectures/issues/1450#issuecomment-7646774448). I found no prior solution of the pointwise problem in that bounded search. This is a written research argument without independent review or Lean verification.

The [finite check](check_loss.py) constructs 140 systems of digit bounds using the Chinese remainder theorem. Run `python3 -I -O -B check_loss.py` in this directory. It tests 5,266 multipliers by exact fractions and independently by the factorial valuation formula. All 2,667 open-box hits pass the valuation test. Another 21 valid indices are on excluded boundaries. Four finite boxes have no hits. The theorem concerns a proportion tending to one for sufficiently long blocks and large prime sets. These small examples test the conversion to binomial coefficients only.
