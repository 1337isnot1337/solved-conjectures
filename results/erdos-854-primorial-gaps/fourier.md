# Fourier estimate for a translated lower sieve

Use the [weights, cutoffs and estimates (1)–(5)](rosser.md). As there, constants may depend on the fixed $`0<\rho<1/2`$. The residues can be arbitrary and vary with $`N`$. Fix a smooth nonnegative function $`\psi`$ supported in $`(0,1)`$ and bounded by 1. Put $`e(t)=\exp(2\pi i t)`$,

```math
w(n)=\psi(n/N)v(n),\qquad
\widehat w(\alpha)=\sum_n w(n)e(\alpha n),\qquad
\widehat\psi(u)=\int_{\mathbb R}\psi(t)e(ut)\,dt.
```

Set $`Q=L^{200}`$. The arcs $`\alpha=a/q+\beta`$ with $`a/q`$ reduced modulo 1, $`q\le Q`$, $`|\beta|\le 2Q/N`$ are disjoint for large $`N`$. The rational 0 has denominator 1. Uniformly on these arcs we claim

```math
\widehat w(\alpha)
=N\widehat\psi(N\beta)e(ac_q/q)K(q)+O_\psi(N/L^{3+\rho/2}). \tag{6}
```

The main term is zero for nonsquarefree $`q`$, in which case the phase need not be defined. Off the arcs the claim is $`\widehat w(\alpha)\ll_\psi N/L^{3+\rho/2}`$. The saving beyond $`N/L^3`$ will allow convolution with a set of density just $`1/L^2`$.

## On the arcs

Poisson summation gives the contribution for each retained $`d`$, apart from its sign, as

```math
\frac Nd \sum_{j\in\mathbb Z} e(jc_d/d)\widehat\psi\big(N(\alpha-j/d)\big).
```

Taking $`j=ad/q`$ when integral gives exactly the main term of (6). We bound everything else absolutely. For $`d\le N/Q^3`$, the distance from $`ad/q`$ to any remaining integer is at least $`1/q`$ and $`|\beta|d\le 2/Q^2`$. Quadratic decay gives an error $`O_\psi(q^2d/N)`$ per divisor. Their sum is $`O_\psi(N/Q^4)`$.

We can discard all larger $`d`$ whose prime factors are at most $`R=\exp(L/\ell^2)`$. The full absolute contribution per divisor is $`O_\psi(N/d)`$, since $`d<N`$. With $`\xi=1/\log R`$ the reciprocal sum on this exceptional set is at most

```math
(N/Q^3)^{-\xi}\prod_{p\le R}(1-p^{-1+\xi})^{-1}
\ll e^{-\ell^2+o(1)}\log R.
```

Here one uses $`\sum_{p\le R}(p^\xi-1)/p=O(1)`$, as in (5). This is smaller than every fixed negative power of $`L`$.

Split the remaining divisors into dyadic ranges $`U<d\le 2U`$ with $`U\ge N/(2Q^3)`$. Write $`d=mp`$ with $`p>R`$ its largest prime. Fix a cofactor $`m`$ that occurs, and put $`P=U/m`$, $`W=N/U`$, $`b=|\beta|U`$. In bounding the error from above allow all primes in $`(P,2P]`$, where $`P>R/2`$. Write $`h=q/\gcd(q,m)`$. For every nonmain term set

```math
n=h(amp/q-j)\in\mathbb Z\setminus\{0\}.
```

When $`h>1`$, $`n`$ specifies a single invertible class for $`p\bmod h`$, since $`p>q`$ for large $`N`$ and $`am/\gcd(q,m)`$ is invertible modulo $`h`$. A noninvertible class contributes nothing. When $`h=1`$ there is no restriction.

For $`\delta\ge1/W`$ the condition

```math
|n/h+\beta mp|\le\delta
```

allows at most $`2h(2b+\delta)`$ nonzero integers $`n`$. For each, the prime lies in an interval of length at most $`2P\min(1,\delta/b)`$, using 1 in the minimum when $`b=0`$. Enlarge the interval to this upper length to count primes. It is at least $`P/Q`$ because $`b\le 2Q/W`$. Its logarithm after division by $`h`$ is comparable to $`\log P`$. Brun–Titchmarsh (the ordinary upper prime bound in intervals for modulus 1) therefore bounds the total number of pairs $`(p,j)`$ by

```math
\ll \frac h{\varphi(h)}\frac P{\log P}\,(b+\delta)\min(1,\delta/b)
\ll \frac q{\varphi(q)}\frac P{\log P}\,\delta.
```

The Poisson argument has absolute value $`(N/d)|n/h+\beta mp|`$. Summing over $`\delta=2^r/W`$, $`r\ge0`$, with the prefactor $`O(W)`$ and rapid decay, gives total error $`O_\psi((q/\varphi(q))P/\log P)`$ at this cofactor.

To sum over $`m`$, take primes $`2P<p'\le4P`$. There are $`\gg P/\log P`$ of them. Each $`mp'`$ belongs to $`\mathcal R(4D,4z)`$. Indeed an original $`p`$ existed for this $`m`$, and the replacement increases the largest prime by a factor less than 4. That prime occurs to power one in every even-position constraint. We can recover $`m`$ by deleting the largest prime, and $`2U<mp'\le4U`$ permits bounded overlap across dyadic blocks. By (4) the total error is

```math
\ll_\psi \frac q{\varphi(q)}\frac{D}{L^2}
\ll_\psi \frac{N\log(2Q)}{L^{3+\rho}},
```

using even the elementary bound $`q/\varphi(q)\ll\log(2q)`$. This proves (6).

## Off the arcs

Choose a reduced Dirichlet approximant with $`q\le N/Q`$, $`|\alpha-a/q|\le 2Q/(qN)`$ and $`|\alpha-a/q|\le 1/q^2`$, by using denominator bound $`\lfloor N/Q\rfloor`$. Necessarily $`q>Q`$. Write $`\|x\|`$ for distance to an integer.

For $`d\le N/L^8`$ sum the elementary progression bounds $`O_\psi(\min(N/d,\|\alpha d\|^{-1}))`$ over all $`d`$, by partial summation. On $`U<d\le2U`$ this is

```math
\ll_\psi N/q+(U+q)\log(2q).
```

In blocks of at most $`q/2`$ integers the points modulo one have mutual spacing at least $`1/(2q)`$. Each block contributes $`O(N/U+q\log(2q))`$, and if $`2U<q/2`$ the distance to zero is also at least $`1/(2q)`$ so the first summand drops out. The summed contribution is $`O_\psi(N/L^6)`$.

For $`N/L^8<d<D`$ we use the following bound, uniform on subintervals $`J`$ of this range and for $`1\le h\le L^8`$,

```math
\left|\sum_{d\in\mathcal R(D,z)\cap J}e(h\alpha d)\right|\ll N/L^{50}. \tag{7}
```

To see why it suffices, put $`W=N/U`$ again for $`U<d\le2U`$, starting the dyadic decomposition at $`N/L^8`$. By Poisson summation and decay, the individual absolute contribution is

```math
\ll_\psi W(1+W\|\alpha d\|)^{-3}.
```

For $`0<\Delta\le1/2`$ with $`\Delta\ge 1/W`$, majorize the indicator of $`\|x\|\le\Delta`$ by a constant times $`F_m(x)/m`$, where $`F_m`$ is the Fejér kernel of integral 1 and $`m=\max(1,\lfloor1/(2\Delta)\rfloor)`$. Its normalized coefficients have sum 1 and constant term $`O(\Delta)`$. By (7) the number of such $`d`$ with $`\|\alpha d\|\le\Delta`$ is $`O(\Delta\#(\mathcal R\cap J)+N/L^{50})`$. Summing the decaying bounds on dyadic neighborhoods of zero gives

```math
\ll_\psi \#(\mathcal R\cap J)+WN/L^{50}
```

per block. Use (4), $`W\le L^8`$ and at most $`O(L)`$ blocks. This proves the claimed error off the arcs.

## Bilinear estimate for the support

To prove (7), split each decreasing prime string at the first prefix $`u\ge N^{1/4}`$, and call the complementary product $`v`$. Then

```math
N^{1/4}\le u\le N^{3/4},\qquad
N^{1/4}/L^8< v\le N^{3/4}.
```

The factors are nontrivial. Membership of $`u`$ in the support and $`u/P^-(u)<N^{1/4}`$ are conditions on $`u`$ alone, where $`P^-`$ is the least prime. Separate the two parities of its number of prime factors. The remaining conditions are squarefreeness of $`v`$, the comparison $`P^+(v)<P^-(u)`$ with $`P^+`$ the largest prime, two comparisons for $`uv\in J`$, and $`uF(v)<D`$. In the last comparison $`F(v)`$ is the maximum of 1 and the products of preceding primes in $`v`$ times the cube of the next prime at each position of even *total* index. These conditions are necessary and sufficient.

In dyadic boxes $`u\asymp U_1`$, $`v\asymp U_2`$, each comparison of a function of $`u`$ with a function of $`v`$ costs $`O(L)`$ in passing to separated bounded coefficients. Explicitly, rank the two finite lists of values together, giving equal values equal rank. Express the interval of permissible rank differences by finite Fourier inversion on a cyclic group of order more than twice the rank range and $`O(N)`$. The sum of absolute normalized coefficients is $`O(L)`$ by the geometric series bound. Each character separates. Thus it suffices to bound ordinary bilinear sums with coefficients of modulus at most 1, at a cost of $`O(L^4)`$ per box and $`O(L^2)`$ boxes.

For completeness, by Cauchy–Schwarz and summing a geometric progression the squared bilinear sum is

```math
\ll U_1 U_2\left(U_1+
\sum_{1\le t\le 2U_2}\min(U_1,\|h\alpha t\|^{-1})\right).
```

The sum is bounded by extending to all integers up to $`2hU_2`$ in place of $`ht`$. The same spacing argument as before gives $`O((1+hU_2/q)(U_1+q\log(2q)))`$. On every contributing box $`N/L^8\ll U_1U_2\ll N`$, both factors are $`\gg N^{1/4}/L^8`$, and $`L^{200}<q\le N/L^{200}`$. On dividing by $`(U_1U_2)^2`$, the upper bound for the square is

```math
\ll \frac1{U_2}+\frac hq+\frac{qL}{U_1U_2}+\frac{hL}{U_1}
\ll L^{-180}.
```

Taking square roots and including separation and summation costs proves (7).
