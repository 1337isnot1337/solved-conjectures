# One stride for independent binary choices in a prime cycle

For $`D\ge2`$ and $`x\in\mathbb F_p^\times`$, call a positive stride $`q`$ free if the $`2^D`$ binary sums of $`1,x^q,\ldots,x^{(D-1)q}`$ are distinct. Including the gaps, these positions fit in width $`1+(D-1)q`$. All logarithms below are natural unless a base is shown. Put $`L_D=\log(2D)`$ and $`J_D=\log\log(3D)`$.

There are absolute constants $`C_0,C_1`$ with the following property. At **every prime** and every multiplier of order $`r`$ satisfying

```math
        \log p\ge C_0D L_D^2,\qquad \varphi(r)\ge D,
```

some **prime** stride $`q`$ is free and satisfies

```math
             q\le C_1\frac{L_D^4}{J_D^3}.                         \tag{1}
```

In particular, at $`n=\lceil\log_2 p\rceil`$ and $`r\ge n`$, one arithmetic progression among the first $`n`$ positions supplies $`D\gg n(\log\log n)^3/(\log n)^4`$ independent bits. For $`D=t(t+1)/2`$, group its successive positions into rows of lengths $`1,\ldots,t`$. The row alphabets have sizes $`2,4,\ldots,2^t`$, and addition is injective on their entire Cartesian product. Their total width is $`O(t^2(\log(2t))^4/(\log\log(3t))^3)`$.

The test uses only the prime field. Try primes $`q`$ in increasing order. Start with $`A=\{0\}`$ and at each site $`j=0,\ldots,D-1`$ form $`A+x^{jq}`$. If it intersects $`A`$, reject $`q`$. Otherwise replace $`A`$ by their union. A stride that completes the loop returns the required progression and its rows. Each surviving prefix doubles at every step, so the test takes $`O(2^D)`$ expected hash-table operations per candidate. Testing in order requires no knowledge of the constants in (1).

## Degree-preserving primes

Test stride $`2`$ first. If it fails, subtract two coincident words at $`x^2`$, divide out the initial monomial, and choose the leading sign positive. This gives a monic signed polynomial $`F`$, of degree at most $`D-1`$ with constant term $`\pm1`$, such that $`F(x^2)=0`$. Select a monic irreducible integral factor $`P`$ of $`F(T^2)`$ satisfying $`P(x)=0`$ modulo $`p`$. Its root $`\alpha`$ is an algebraic unit of degree $`d\le2(D-1)`$. Write $`H=\log M(P)=\sum_\sigma\log^+|\sigma\alpha|`$. Jensen's formula and Parseval give $`M(F(T^2))=M(F)\le\|F\|_2\le\sqrt D`$. Monic integral factors have measure at least one, so $`H\le\frac12\log D`$.

First suppose $`\alpha`$ is nontorsion. For a prime $`q`$ put $`K=\mathbb Q(\alpha)`$, $`E=\mathbb Q(\alpha^q)`$, and $`e=[K:E]\le q`$. If $`e=q`$ then $`q\mid d`$. If $`1<e<q`$, put $`z=N_{K/E}(\alpha)`$. Since $`z^q=(\alpha^q)^e`$, choose $`a,b\in\mathbb Z`$ with $`ae+bq=1`$. Then $`\gamma=z^a(\alpha^q)^b\in E`$ satisfies $`\gamma^q=\alpha^q`$. The quotient $`\alpha/\gamma`$ is a primitive $`q`$th root of unity in $`K`$, since $`\alpha\notin E`$. Among the primes in $`[U,c_0U]`$ for which $`e>1`$, the product of the first type divides $`d`$, and the compositum of the cyclotomic fields from the second type has degree $`\prod(q-1)\le d`$. This excludes $`O(\log(2d)/\log U)`$ primes when $`U\ge4`$.

Choose $`U=C L_D\max(1,H^{-1})`$. For an absolute $`c_0`$ the elementary Chebyshev estimates give $`\gg U/\log U`$ primes in $`[U,c_0U]`$. Taking $`C`$ large, a fixed positive fraction preserve the degree. For any such $`q`$, the log measure of $`\alpha^q`$ is $`qH>\frac12\log D`$. Every nonzero signed polynomial $`G`$ of degree below $`D`$ has $`M(G)\le\sqrt D`$ by Parseval and Jensen, so $`G(\alpha^q)\ne0`$. Moreover

```math
  \log\big|N_{K/\mathbb Q}G(\alpha^q)\big|
     \le d\log D+(D-1)qH\le C_2 D L_D^2.                          \tag{2}
```

If $`G(x^q)=0`$ in the prime field, the determinant of multiplication by $`G(\alpha^q)`$ on $`\mathbb Z[\alpha]`$ vanishes modulo $`p`$, by the evaluation quotient $`\alpha\mapsto x`$. This contradicts (2) when $`C_0>C_2`$. Finally Dobrowolski's bound gives $`H\gg(J_D/L_D)^3`$ uniformly for $`d<2D`$, including bounded degrees. This proves (1). Under a positive Lehmer gap the same argument gives $`q=O(\log(2D))`$. [Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*](https://doi.org/10.4064/aa-34-4-391-401)

If $`\alpha`$ has order $`u`$, then $`r\mid u`$ and $`\varphi(r)\le\varphi(u)=d<2D`$. One has $`u\le2d^2`$, by multiplying $`\varphi(\ell^a)^2/\ell^a\ge1`$ over prime powers, with the single exception $`\ell^a=2`$ contributing $`1/2`$. Hence a prime $`q\ll\log(2D)`$ coprime to $`u`$ exists by Chebyshev's estimates. Now $`\alpha^q`$ has degree $`d\ge D`$, and every nonzero signed difference through width $`D`$ has nonzero norm at most $`D^d<p`$. Evaluation gives the same conclusion.

To see the consequence for $`r\ge n`$, note that $`u/\varphi(u)\le1+\omega(u)`$, where $`\omega`$ counts distinct prime divisors. Indeed the $`i`$th prime divisor is at least $`i+1`$. Together with $`u\le2\varphi(u)^2`$ this gives $`u\ll\varphi(u)\log(2\varphi(u))`$. Take $`D=\lfloor c n(\log\log n)^3/(\log n)^4\rfloor`$ with $`c>0`$ sufficiently small. Then $`\varphi(r)<D`$ would force $`r<n`$, (2) costs $`o(\log p)`$, and (1) gives $`1+(D-1)q\le n`$.

## A logarithmic obstruction for every choice of stride

For each sufficiently large $`D`$, put $`b=\lfloor c\log D\rfloor`$ and $`e=\mathop{\mathrm{lcm}}(1,\ldots,b)`$. Chebyshev's upper bound for $`\sum_{\ell^j\le b}\log\ell`$ over prime powers permits an absolute $`c>0`$ such that $`2e+1\le D`$. Let $`\phi=(1+\sqrt5)/2`$ and $`\alpha=\phi^{1/e}>0`$. At each $`1\le k\le b`$ the nonzero signed polynomial

```math
                       T^{2e/k}-T^{e/k}-1                           \tag{3}
```

annihilates $`\alpha^k`$ and has degree below $`D`$. All these collisions persist at every prime-field reduction of $`\alpha`$.

For each fixed $`D`$ there are arbitrarily large such reduction primes by Schur's theorem applied to the minimal polynomial $`P`$ of $`\alpha`$. They even include the positive-density primes splitting completely in its splitting field. At every reduction of multiplicative order $`r`$, the nonzero norm of $`\alpha^r-1`$ is a multiple of $`p`$. Since $`P`$ divides $`T^{2e}-T^e-1`$, its Mahler measure is at most $`\phi`$. Hence $`p\le 2^{\deg P}\phi^r`$. As $`\phi<2`$, every sufficiently large reduction prime for this fixed $`D`$ has $`r\ge\lceil\log_2p\rceil`$ and consequently $`\varphi(r)\ge D`$.

For precision, let $`W(D)`$ be the supremum of the minimum width $`1+(D-1)k`$ for a free **integer** stride, over primes and multipliers satisfying the two hypotheses preceding (1) and $`r\ge\lceil\log_2p\rceil`$. The bounds just proved give

```math
             D\log(2D)\ll W(D)\ll D\,\frac{L_D^4}{J_D^3}.
```

Under a positive Lehmer gap, $`W(D)=\Theta(D\log(2D))`$. The same bounds hold when the minimum is taken over prime strides alone. This supremum allows $`p`$ to grow arbitrarily large relative to each prescribed $`D`$. The next construction also gives a logarithmic obstruction with $`D`$ increasing on each dyad.

## A growing obstruction at marks with many ordinary sums

Put $`L=\log X`$, and let $`b`$ be the largest integer for which $`e=\mathop{\mathrm{lcm}}(1,\ldots,b)\le L/(\log L)^6`$. The prime number theorem in the form $`\log\mathop{\mathrm{lcm}}(1,\ldots,j)\sim j`$ gives $`b=(1+o(1))\log L`$. In each sufficiently large dyad $`X<p\le2X`$ there are $`\gg X/(L\log b)`$ primes with a multiplier $`x`$ of order $`\gg\sqrt{X/\log b}`$ for which **every** stride $`k\le b`$ fails at **every** $`D\ge2e+1`$. This includes the growing bit count supplied by (1), as well as $`D\asymp\log p`$. At these same marks the ordinary list of width $`n=\lceil\log_2p\rceil`$ contains at least $`n/2`$ independent sites and satisfies $`\log|S_n(x)|=n\log\phi+O(e)`$, where $`S_n(x)`$ denotes all ordinary binary sums.

Take the modulus $`M=4\prod_{3\le\ell\le b}\ell\le4e`$, with the product over odd primes. Among its reduced classes require $`p\equiv3\bmod4`$, $`p\equiv-1\bmod5`$, and $`p\not\equiv1\bmod\ell`$ for every other odd $`\ell\le b`$. The fraction of reduced classes retained is $`\frac18\prod_{\ell\ne5,\ 3\le\ell\le b}(1-1/(\ell-1))\asymp1/\log b`$. Indeed, the ratio of each odd-prime factor to $`1-1/\ell`$ is $`1-1/(\ell-1)^2`$, so Mertens' product theorem applies. The Siegel–Walfisz theorem gives $`\gg X/(L\log b)`$ primes in the dyad after summing over those classes. Its error is uniform for $`M\le4L`$ and can be taken $`O(X/L^4)`$ per class. [Walfisz, *Zur additiven Zahlentheorie II*](https://doi.org/10.1007/BF01218882)

The congruences imply $`\gcd(e,p-1)=2`$ and that $`5`$ is a square modulo $`p`$. The two roots of $`Y^2-Y-1`$ have product $`-1`$, a nonsquare, so exactly one root $`y`$ is a square. The $`e`$th powers in the cyclic group $`\mathbb F_p^\times`$ are exactly the squares. Choose $`x`$ with $`x^e=y`$. Formula (3) now excludes all the indicated strides. Primes at which either golden root has order at most $`U`$ divide $`\prod_{j\le U}N_{\mathbb Q(\phi)/\mathbb Q}(\phi^j-1)`$, a nonzero integer of log absolute value $`O(U^2)`$. Taking $`U=c\sqrt{X/\log b}`$ with small absolute $`c`$, removal costs $`O(c^2X/(L\log b))`$ primes. Every surviving $`x`$ has order at least that of $`y`$.

For the ordinary sums put $`\beta=\phi^{1/e}>0`$ and $`s=[\mathbb Q(\beta):\mathbb Q(\phi)]\le e`$. The relative norm $`z`$ of $`\beta`$ is a unit with $`z^e=\phi^s`$. In the positive real embedding $`|z|=\phi^{s/e}>1`$. Any real quadratic unit of modulus $`v>1`$ has $`v\ge\phi`$: its absolute trace is either $`v-1/v`$, a positive integer, or $`v+1/v`$, an integer at least three. Thus $`s=e`$ and $`T^{2e}-T^e-1`$ is irreducible. Its Mahler measure is $`\phi`$. Every nonzero native signed value of width $`n`$ has norm bounded by $`n^{2e}\phi^{n-1}<p`$, as $`e\log n=o(\log p)`$. Consequently the entire binary partition transfers to the chosen $`x`$.

The powers $`1,\beta,\ldots,\beta^{e-1}`$ are independent over $`\mathbb Q(\phi)`$. Keep the positions $`i<n`$ with $`i\bmod 2e<e`$. These are at least $`n/2`$ sites, and within each residue class modulo $`e`$ their values use consecutive powers of $`\phi^2>2`$, hence are independent. More precisely, all ordinary positions split into $`e`$ independent classes with golden powers. A length-$`j`$ golden class has $`\Theta(\phi^j)`$ values with absolute constants. Its adjacent real gaps are at most one by successively adjoining each translated copy, since $`\phi^i\le1+\sum_{h<i}\phi^h`$. Distinct real sums are separated by at least $`1-\phi^{-1}`$, by their nonzero integer norm and the geometric-series bound at the other embedding. The real range has length $`(\phi^j-1)/(\phi-1)`$. Multiplying the class sizes proves the claimed estimate.

## If the stride must be a power of two

For dyadic strides the field-size and order assumptions can be weakened to $`\log p>2D\log D`$ and $`\varphi(r)\ge D`$. If stride one fails, use its signed polynomial directly, so the marked factor $`P`$ has degree $`d\le D-1`$ and is noncyclotomic since a torsion label would have degree at least $`\varphi(r)`$. Its house $`R=\max_\sigma|\sigma\alpha|`$ satisfies $`R\ge2^{1/(4d)}`$ by Dimitrov's theorem on $`T^dP(1/T)`$, whose constant coefficient is one. Write $`H_k=\log M(\alpha^k)`$. Stop at the least power of two $`k`$ with $`R^k\ge2`$ or $`H_k>\frac12\log D`$. Then $`k<8d`$. A nonzero signed polynomial of degree below $`D`$ cannot vanish at $`\alpha^k`$ by leading-term dominance in the first case or the measure bound in the second. At the stopping time $`H_k\le\log D`$, because $`H_1\le\frac12\log D`$ and $`H_{2j}\le2H_j`$ by the power-degree formula. Its signed values have log absolute norms in $`\mathbb Q(\alpha^k)`$ at most $`d\log D+(D-1)H_k<2D\log D`$. Reduction sends $`\alpha^k`$ to $`x^k`$, so $`k`$ is free and the physical width is at most $`1+8(D-1)^2`$. [Dimitrov, *The Schinzel–Zassenhaus conjecture*](https://annals.math.princeton.edu/articles/22975)

This quadratic width is sharp for dyadic strides. For $`D\ge3`$ choose $`e`$ to be the largest power of two at most $`(D-1)/2`$. At **every prime** $`p\equiv19\bmod20`$ choose a square golden root $`y`$ and $`x`$ with $`x^e=y`$ as above (when $`e=1`$ simply take $`x=y`$). Every dyadic $`k\le e`$ fails by (3). The next stride $`2e`$ evaluates at $`y^2`$. Every nonzero signed $`G`$ of degree below $`D`$ is nonzero at $`\phi^2>2`$, with norm strictly less than $`\phi^{2D}`$: the two geometric-series bounds have denominator product $`(\phi^2-1)(1-\phi^{-2})=1`$. Thus $`2e`$ is the least free dyadic stride whenever $`\phi^{2D}\le p`$, even for $`D`$ growing with $`p`$. The order of $`x`$ is at least that of $`y`$, which exceeds $`\log_2 p`$ for all sufficiently large such primes by $`p\le4\phi^{\mathrm{ord}_p(y)}`$. In particular the worst dyadic width under the hypotheses of this section is $`\Theta(D^2)`$, or $`\Theta(t^4)`$ for $`D=t(t+1)/2`$.
