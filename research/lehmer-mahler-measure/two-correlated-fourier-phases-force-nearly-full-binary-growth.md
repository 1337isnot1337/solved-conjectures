# Two correlated Fourier phases force nearly full binary growth at logarithmic width

Let $`p`$ be an odd prime, $`n=\lfloor\log_2 p\rfloor`$, and $`y\in\mathbb F_p^\times`$ have order greater than $`2n`$. Let $`\mu_y`$ be the law of the sum of independent fair bits times $`1,y,\ldots,y^{n-1}`$. Define its effective support size and ordinary support size by

```math
 K_2(y)=\left(\sum_a\mu_y(a)^2\right)^{-1},\qquad
 K(y)=|\{a:\mu_y(a)>0\}|.
```

Cauchy–Schwarz gives $`K_2\le K`$. On **one set of primes of relative density one**, the following statements hold simultaneously for all these multipliers.

* For a uniform frequency $`\xi\in\mathbb F_p`$, each pair of distinct phases $`(\xi y^i/p,\xi y^j/p)`$ is close to the product of its two grid marginals. The error on every pair of arcs of the circle is $`O(n^9 K_2/p)`$.
* Put $`f_p(t)=\ln|1+\exp(2\pi i t/p)|`$. The $`n\times n`$ covariance matrix $`\Gamma_y`$ of the entire vector $`(f_p(\xi y^i))_{i<n}`$ satisfies
```math
             \|\Gamma_y-(\pi^2/12)I_n\|_{\mathrm{op}}
                        \le C n^{10}K_2(y)/p.                             \tag{1}
```
  Thus a covariance discrepancy $`\delta`$ detected by any unit vector of weights implies $`K(y)\ge K_2(y)\ge c\delta p/n^{10}`$. This remains informative when the discrepancy decreases as a power of $`p`$.

Here the notation $`t/p`$ represents division of a residue representative by $`p`$ and passage to the circle. The Fourier coefficient of the binary law, evaluated at $`\xi`$, has modulus $`2^{-n}\exp(\sum_{i<n}f_p(\xi y^i))`$. An earlier all-prime variance formula shows that a fixed discrepancy in the equal-weight test forces a positive exponential support rate. Bound (1) gives the exponent one, up to logarithmic factors, for fixed discrepancy on the stated prime set, and applies to all weights at once. [Earlier variance formula](https://github.com/1337isnot1337/solved-conjectures/blob/0dfe7dea10ac4170ec9a6d0bee6ac0ee35023c09/research/lehmer-mahler-measure/the-logarithmic-fourier-spectrum-of-binary-power-sums-in-a-prime-cycle.md)

## The cost of a rational reading at any lag

For $`z\in\mathbb F_p^\times`$, let $`d_p(z)`$ be the least product $`|a|b`$ among representations $`a\equiv bz\bmod p`$ by coprime integers with $`a\ne0`$, $`b>0`$, and $`p\nmid ab`$. Put

```math
                       D=\min_{1\le j\lt n}d_p(y^j).
```

For sufficiently large primes in a set of relative density one,

```math
                    \sum_a\mu_y(a)^2\le C D n^7/p.                        \tag{2}
```

Using the product of numerator and denominator costs one power of $`D`$ when counting possible labels. This also handles a small numerator and a large denominator, or the reverse.

Work on $`X=2^n\le p<2X`$. A single reduced rational $`a/b\ne0,\pm1`$ has no algebraic unit among the roots of $`bT^j-a`$. Otherwise its $`j`$-th power would be a rational algebraic unit. A difference $`F`$ of two unequal binary words, after removing an initial monomial, is up to sign monic with constant coefficient $`\pm1`$, or is a nonzero constant. Hence the integer resultant $`\mathop{\mathrm{Res}}(bT^j-a,F)`$ is nonzero. This remains true before removing an initial monomial because $`a\ne0`$. The product over the $`j`$ roots, including the leading-coefficient factor, gives

```math
        |\mathop{\mathrm{Res}}(bT^j-a,F)|
                 \le n^j\max(|a|,b)^{\,n-1}.
```

At any prime where $`y^j=a/b`$ and $`F(y)=0`$, this integer is divisible by $`p`$. For $`j<n`$ and $`|a|b\le 2X`$, its absolute value therefore has $`O(n)`$ distinct prime divisors in the dyad. Sample the two words independently and uniformly. The event that they are identical has probability $`2^{-n}`$. For any fixed label $`(a,b,j)`$, it follows that the sum over dyadic primes of the maximum, over its modular roots, of the excess collision probability $`\sum\mu_y^2-2^{-n}`$ is $`O(n)`$. The maximizing root can be chosen separately at each prime before sampling.

For $`d\le 2X`$, there are $`O(d\ln(2d))`$ signed rational labels of product at most $`d`$, since their number is bounded by $`2\sum_{b\le d}\lfloor d/b\rfloor`$. Including all lags and summing the preceding estimate costs $`O(d n^3)`$. Thus outside $`O(X/n^4)`$ primes the excess collision probability for every such label is at most $`d n^7/X`$. Union over $`O(n)`$ dyadic values of $`d`$ costs $`O(X/n^3)`$ primes in the dyad. The resulting exclusions have relative prime density zero by the prime number theorem and summation over dyads. Every residue has a representative with $`b=1`$ and $`|a|\le p/2`$. Also $`y^j\ne\pm1`$ for the lags in question by the order bound, so its minimizing label was counted. Taking the first dyadic cap above $`D`$, absorbing the diagonal term, and using $`p<2X`$ proves (2).

## Transfer to every pair of Fourier phases

Use the normalized additive Fourier transform on $`\mathbb F_p`$, representing each frequency $`k`$ by its least absolute representative. Suppose functions $`f,g`$ have $`|\widehat f(k)|\le A/|k|`$ and $`|\widehat g(k)|\le B/|k|`$ for $`k\ne0`$. For $`i<j`$, orthogonality gives

```math
 \left|\mathop{\mathrm{Cov}}(f(\xi y^i),g(\xi y^j))\right|
        \le AB \sum_{\substack{0<|k|,|l|\le(p-1)/2\\ k\equiv l y^{j-i}\bmod p}}
                         \frac1{|k l|}
        \le C AB \frac{n^2}{D}.                                         \tag{3}
```

Use the Hermitian covariance for complex functions. To prove the second inequality, take one sign choice and a dyadic box $`K_0\le |k|<2K_0`$, $`L_0\le|l|<2L_0`$. Every point in it has $`|kl|\ge D`$, since dividing out its integer gcd yields an eligible rational representation. Thus an occupied box has $`K_0L_0>D/4`$. Divide the $`k`$-interval into $`\lceil2K_0L_0/D\rceil`$ equal strips. Two different points in one strip would give $`0<|\Delta k\,\Delta l|<D`$ and $`\Delta k\equiv y^{j-i}\Delta l\bmod p`$, contradicting minimality. Neither coordinate difference can be zero for different points, since the other would also be zero modulo $`p`$. Hence each occupied box contributes $`O(1/D)`$, and there are $`O(n^2)`$ boxes. By (2), $`1/D\le C n^7 K_2/p`$.

An arc indicator on the prime grid has $`|\widehat f(k)|\le1/(2|k|)`$ at nonzero frequencies by the finite geometric sum. Equations (2) and (3) therefore give the claimed rectangle bound, uniformly over the arcs.

For the logarithm one has

```math
       \widehat f_p(k)=\frac{(-1)^{|k|+1}}{2|k|}+O(1/p)
                 \qquad(0<|k|\le(p-1)/2).
```

Indeed, expand $`\ln|1+r\exp(2\pi i t/p)|`$ for $`0<r<1`$ and collect harmonics in each residue class. On each side of the closest representative their signs alternate since $`p`$ is odd, and the first omitted magnitude is $`O(1/p)`$. Let $`r\uparrow1`$, which is valid on the finite grid. Parseval now gives single-site variance $`\pi^2/12+O((\ln p)/p)`$, since twice the sum of the squares of $`1/(2k)`$ for $`k\ge1`$ is $`\pi^2/12`$. All off-diagonal entries are bounded by (3). The maximum absolute row sum gives (1).

## Where the excess collision probability can occur

For a concrete example take Lehmer's degree-ten Salem number $`\beta`$, with $`\theta=\log_2\beta\approx0.234`$. On a positive-density set of split primes, a reduction $`y`$ has order above $`p^{1/3}`$ and simultaneously

```math
    K_2(y)\le K(y)\le p^{\theta+o(1)},\qquad
    \|\Gamma_y-(\pi^2/12)I_n\|_{\mathrm{op}}\le p^{-(1-\theta)+o(1)}.         \tag{4}
```

To see the support bound, embed the fixed order $`\mathbb Z[\beta]`$ into its real Minkowski space. The absolute value of each coordinate of a word is at most $`n\max(1,|\sigma\beta|)^{n-1}`$ at the embedding $`\sigma`$. Counting lattice cells gives $`O_\beta(n^{10}\beta^n)`$ native endpoints, and reduction can only lower the count. Chebotarev gives positive density for splitting of the fixed normal closure. Exclude also primes dividing a nonzero norm of $`\beta^j-1`$ with $`j\le(2X)^{1/3}`$ in a dyad. The log of the product of all these absolute norms is $`O_\beta(X^{2/3})`$, from the fixed conjugates. This excludes a relative-density-zero set and ensures the order bound for every reduction. Intersect with the density-one set for (1). [The polynomial and Salem number](https://mathworld.wolfram.com/LehmersMahlerMeasureProblem.html)

For independent uniform continuous phases, the mean of the product of $`n`$ squared cosine factors would be $`2^{-n}`$. For the phases in (4) that same mean over the prime grid equals $`\sum\mu_y^2\ge p^{-\theta-o(1)}`$ by Parseval. Thus a polynomial excess in the collision probability coexists with polynomially precise pairwise equidistribution, in an actual high-order prime-field family. A bound on the simultaneous concentration of more phases is still needed for the uniform high-order growth problem.
