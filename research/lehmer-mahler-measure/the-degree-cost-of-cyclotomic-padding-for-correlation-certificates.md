# The degree cost of cyclotomic padding for correlation certificates

Let $`P`$ be any polynomial of positive degree $`d`$. Adjoining cyclotomic factors of total degree at most $`d`$ preserves Mahler measure but can make the degree needed for bounded coefficient correlations very large. At a fixed finite cost bound $`B`$, even a single irreducible cyclotomic factor can force degree $`\gg_B d\log\log d`$. An arbitrary squarefree cyclotomic factor can force degree $`\exp(c_B\sqrt{d\log d})`$. Both assertions hold for **every** sufficiently large $`d`$ and every choice of $`P`$ in that degree. For a nontorsion irreducible input, its original factor still occupies at least half the total degree.

Conversely, an existing cost-$`B`$ certificate of degree $`E`$ for $`P`$ can absorb one arbitrary cyclotomic factor, including repetitions of that factor, in degree $`E+O_B(d\log\log(3d))`$. It can absorb any product of cyclotomic factors of total degree at most $`d`$, with arbitrary multiplicities, in degree $`E+\exp(O_B(\sqrt{d\log(2d)}))`$. The resulting cost is bounded solely in terms of $`B`$. Thus these two worst-case degree scales for preserving bounded cost are sharp. The corresponding question at degree $`O(d)`$ for a specially selected multiple of the original nontorsion factor remains open. [Unpadded multiples and the unrestricted degree scale](the-degree-needed-for-a-bounded-correlation-multiple.md).

For a family of polynomial multiples $`Q_j`$ write $`T=\sum_jQ_j(X)\overline{Q_j(1/\bar X)}=\sum g_k X^k`$ and let its cost be $`\ell(T)/g_0`$, with $`g_0>0`$. On the circle $`T\ge0`$ and $`\|T\|_\infty\le B g_0`$ when its cost is at most $`B`$. If a probability measure $`\nu`$ is supported on common circle zeros and all degrees are at most $`E`$, averaging $`T`$ shows that

```math
           (B-1)\max_{1\le k\le E}|\widehat\nu(k)|\ge1 .                \tag{1}
```

## One primitive orbit

For the uniform measure on primitive $`m`$-th roots set $`s=m/\gcd(m,k)`$. Its Fourier coefficient at $`k`$ is $`\mu(s)/\varphi(s)`$: powering maps the primitive $`m`$-th roots uniformly onto the primitive $`s`$-th roots, whose sum is $`\mu(s)`$ by Möbius inversion. Put $`S_B=\max\{s:\varphi(s)\le B-1\}`$ for $`B\ge2`$. Formula (1) gives $`E\ge m/S_B`$ for every multiple of $`\Phi_m`$, and therefore of $`P\Phi_m`$. [Ramanujan sums](https://dlmf.nist.gov/27.10).

For every sufficiently large $`d`$ one can choose $`\varphi(m)\le d`$ and $`m\gg d\log\log d`$. Take the product of odd primes up to $`y=(\log d)/4`$, and include a power of two so the totient is in $`(d/2,d]`$. The odd product is less than $`\sqrt d`$ for large $`d`$ by the prime number theorem. Mertens' product formula gives $`m/\varphi(m)\asymp\log y`$. Conversely, for every $`m`$ with $`\varphi(m)\le d`$ one has $`m\ll\varphi(m)\log\log(3d)`$: the ratio is maximized for a given number of prime factors by taking the smallest primes, and the same product formula gives $`m/\varphi(m)\ll\log\log(3m)`$. The elementary bound $`\varphi(m)\ge\sqrt{m/2}`$ finishes the change from $`m`$ to $`d`$ and follows by multiplying the prime-power inequalities. These estimates establish the factor-order scale.

## Many simultaneously prescribed prime orders

Take all $`r`$ primes in $`[x,2x]`$, with $`x=c\sqrt{d\log d}`$ for a small fixed $`c>0`$. Their factors $`\Phi_p`$ have total degree $`D=\sum_p(p-1)\le d`$ for all large $`d`$ by the prime number theorem, with $`r\asymp x/\log x`$. The uniform measure on the union of their primitive roots satisfies

```math
      \widehat\nu(k)=\frac{\sum_{p\mid k,\ x\le p\le2x}p-r}{D}.
```

Its negative values have magnitude at most $`r/D\le1/(x-1)`$. Hence at fixed $`B`$, (1) forces a positive Fourier coefficient at least $`1/(B-1)`$. Some $`1\le k\le E`$ is divisible by at least $`D/(2x(B-1))\gg_B r`$ distinct listed primes. Taking logarithms gives $`\log E\gg_B r\log x\gg_B\sqrt{d\log d}`$. This test allows arbitrary complex coefficients, arbitrarily many pooled multiples and high coefficient heights.

## A positive mask for all multiplicities of a periodic zero

For integers $`q\ge2,v\ge1`$, there is a nonnegative trigonometric polynomial $`H_{q,v}`$ of degree at most $`\max(1,q(v-1))`$ which vanishes to order at least $`2v`$ at zero angle and satisfies

```math
       \ell\big(H_{q,v}-(1-\cos\theta)\big)
                   \le 1-\cos(\pi/q)\le\frac{\pi^2}{2q^2}.             \tag{2}
```

For the proof let $`s=1/q`$ and expand
```math
      \cos(s\arccos(1-z))=1-\sum_{j\ge1}c_j z^j.
```
The trigonometric differential equation gives $`c_1=s^2`$ and $`c_{j+1}/c_j=(j^2-s^2)/((j+1)(2j+1))`$ for $`j\ge1`$. These coefficients are positive. On $`0\le z<2`$ the Taylor series converges to the displayed function. Letting $`z\uparrow2`$ gives $`\sum c_j2^j=1-\cos(\pi/q)`$ by monotone convergence. Define
```math
        H_{q,v}(\theta)=1-\sum_{j=1}^{v-1}c_j(1-\cos(q\theta))^j
                              -\cos\theta .
```
On $`[-\pi,\pi]`$, the principal angle $`\arccos(\cos(q\theta))/q`$ is at most $`|\theta|`$. Positivity of the omitted Taylor coefficients implies $`H_{q,v}\ge0`$. For $`|\theta|<\pi/q`$ the two cosine evaluations coincide before truncation, so the remainder vanishes to order $`2v`$ at zero. Since the Wiener norm of $`1-\cos(q\theta)`$ is two, (2) follows. By scalar Fejér–Riesz factorization $`H_{q,v}=|F_{q,v}|^2`$ on the circle, where $`F_{q,v}`$ is a polynomial of degree at most the trigonometric degree and has a zero of multiplicity at least $`v`$ at one. The factor can be taken real because $`H_{q,v}`$ is real and even: pair roots under conjugation in the spectral factor and take half of the even multiplicities on the circle.

It follows in particular that a zero of arbitrarily high multiplicity at all $`m`$-th roots can be imposed at pooled cost arbitrarily close to two, in degree $`O_\varepsilon(mv)`$, starting with $`P=1`$. For a general existing pool of cost $`B`$, choose $`q=\lceil10B\rceil`$ and multiply all its members by $`F_{q,v}(X^m)`$. Outside the arcs where the principal argument of $`X^m`$ has magnitude less than $`\pi/(2B)`$, one has $`1-\cos(m\theta)\ge1/(2B^2)`$. The excluded arcs have normalized measure $`1/(2B)`$, so carry at most half of the original energy $`g_0`$. By (2), on their complement $`H_{q,v}(m\theta)\ge1/(4B^2)`$. The new central coefficient is at least $`g_0/(8B^2)`$. The total Wiener norm of the new autocorrelation is at most $`3Bg_0`$ by (2) and submultiplicativity. Thus the new cost is at most $`24B^3`$ in degree $`E+O(Bmv)`$. This construction does not need separation between the new exponent range and the existing certificate. For an integral original pool, rational approximation of the real cofactor after dividing $`F_{q,v}`$ by $`(X-1)^v`$ and clearing a common denominator also gives integral certificates with an arbitrarily small slack in the cost.

## The upper bounds

For a single padding $`\Phi_m^v`$ of total degree at most $`d`$, one has $`mv\ll d\log\log(3d)`$ by the one-orbit order estimate. Impose $`(X^m-1)^v`$ by the mask, giving the asserted upper bound.

For a general product take $`m`$ to be the least common multiple of its orders, and $`v`$ their largest multiplicity. The product divides $`(X^m-1)^v`$ and $`v\le d`$. Also $`\log m\ll\sqrt{d\log(2d)}`$. To see this, assign each maximal prime power $`p^e\mid m`$ to one order $`k`$ divisible by it. For a fixed $`k`$ the sum of the corresponding $`\varphi(p^e)`$ is at most $`2\varphi(k)`$, because for numbers at least two their sum is at most their product if there are at least two factors, and the one possible factor $`\varphi(2)=1`$ costs at most one extra. Summing gives $`\sum_{p^e\parallel m}p^e\le4d`$. Split at $`Y=\sqrt{d\log(2d)}`$. The small prime powers contribute at most the Chebyshev function $`\psi(Y)\ll Y`$ to $`\log m`$, because maximal powers use distinct primes. The large ones contribute $`O(d\log Y/Y)`$ by the monotonicity of $`(\log u)/u`$ for $`u>e`$. This proves the bound. The same least-common-multiple problem describes the maximal order of a torsion element of $`\mathrm{GL}_d(\mathbb Z)`$; the sharper asymptotic for that classical problem is consistent with the scale above. [Nicolas, comparison of maximal orders in integral linear and permutation groups](https://www.impan.pl/shop/en/publication/transaction/download/product/82933).

The [exact verifier](verify_degree_cost_of_correlation_multiples.gp) checks the coefficient norms, zero multiplicities and rational trace evaluations of the positive masks.
