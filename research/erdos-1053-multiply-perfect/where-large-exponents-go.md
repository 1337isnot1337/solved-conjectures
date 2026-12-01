# Where the divisor sums of large prime powers go

Let $`\sigma(n)=kn`$ with $`k`$ integral, and write $`a_p=v_p(n)`$. If $`p^{a_p}`$ has a large exponent, most of the **logarithm** of its divisor sum must come from large primes. Summing this fact gives a restriction applicable to every exponent pattern.

**Theorem.** For $`y\ge2`$ tending to infinity and fixed $`\epsilon>0`$ we have

```math
(1-O_\epsilon(y^{-\epsilon/2}))
\sum_{\substack{p\mid n\\a_p+1\ge y^{1+\epsilon}}} a_p\log p
\le \sum_{\substack{q\mid n\\q>y}}a_q\log q+\log k.
```

Both the error and its threshold are uniform in $`n`$. If the sum on the left is restricted to prime successors $`a_p+1>y`$, the factor on the left may be replaced by one, without any power gap between the successor and $`y`$.

There is also a moment inequality. Put $`g(m)=\sum_{r^j\mid m,\ j\ge1}(\log r)/r^j`$ over prime powers. Then

```math
\sum_{p\mid n}(a_p+1)\log p\,\bigl(\log(a_p+1)-g(a_p+1)\bigr)
\le \sum_{q\mid n}a_q(\log q)^2+O(\log n+(\log k)^2).
```

The correction $`g(m)`$ is $`O(1+\log\log(3m))`$. At a prime $`m`$ it equals $`(\log m)/m`$.

Two consequences describe the distribution of prime factors without a hypothesis on the exponents. Put $`X=\log n`$. For every fixed $`0\lt\delta\lt1/2`$ we have

```math
\sum_{\substack{q\mid n\\q>X^{1/2-\delta}}}a_q\log q
\ge \tfrac12 X-O_\delta(X^{1-\eta}),
\qquad \eta=\delta(1/2-\delta)/2.
```

Also the mean of $`\log p`$ with weights $`a_p\log p/X`$ is at least $`\frac12\log X-O(\log\log X)`$. The first conclusion concerns the total size of the large-prime part, and the second concerns a weighted geometric mean of its prime bases.

### Small prime factors of a geometric sum

For an integer $`u`$, write $`u_{\le y}`$ for the part of $`u`$ supported on primes $`\le y`$, with full multiplicity. If $`m\ge2`$ and $`p`$ is prime, then

```math
\sigma(p^{m-1})_{\le y}\ \mid\ m\!\prod_{\substack{d\mid m\\2\le d\le y}}\Phi_d(p).
```

Here $`\Phi_d`$ denotes the cyclotomic polynomial. For an odd prime $`q\le y`$ contributing to the left, $`q\ne p`$. If $`p\equiv1\pmod q`$, its valuation is just $`v_q(m)`$. Otherwise $`d`$, the order of $`p`$ modulo $`q`$, is at least two, divides $`m`$, and is at most $`q-1`$. All the copies in $`p^d-1`$ belong to $`\Phi_d(p)`$. Lifting the exponent adds exactly $`v_q(m)`$ copies. For $`q=2`$, only odd $`p`$ and even $`m`$ contribute, and the valuation is $`v_2(p+1)+v_2(m)-1`$. Here $`p+1=\Phi_2(p)`$. This proves the divisibility.

Möbius inversion gives $`\log\Phi_d(p)=\varphi(d)\log p+O(1)`$ uniformly, since $`\sum_{j\ge1}|\log(1-2^{-j})|`$ converges. Therefore

```math
\log\bigl(\sigma(p^{m-1})_{\le y}\bigr)
\le \log m+O(\tau(m))+\log p\sum_{\substack{d\mid m\\d\le y}}\varphi(d).
```

The last sum is at most $`y\tau(m)`$. Taking the standard divisor bound $`\tau(m)\ll_\eta m^\eta`$ with $`\eta=\epsilon/[2(1+\epsilon)]`$ makes this at most $`O_\epsilon(m y^{-\epsilon/2})`$ when $`m\ge y^{1+\epsilon}`$. The same bound absorbs $`\log m+\tau(m)`$. Subtracting from $`\log\sigma(p^{m-1})\ge(m-1)\log p`$, and summing the large-prime parts using $`\sigma(n)=kn`$, proves the first assertion. For prime $`m>y`$, the only possible prime factors of $`\Phi_m(p)`$ are $`m`$ itself and primes congruent to 1 modulo $`m`$. All of them exceed $`y`$.

### The logarithmic moment

For a positive integer $`u`$ let $`J(u)=\sum_{q\mid u}v_q(u)(\log q)^2`$. This function is additive on products. For $`d>2`$, a nonprimitive prime dividing $`\Phi_d(p)`$ must be the largest prime factor of $`d`$ and it occurs to exponent one. This standard cyclotomic fact follows from the order formula above by subtracting the valuations at lower indices: for odd $`q`$ the successive nonprimitive indices are $`d=\mathop{\mathrm{ord}}_q(p)q^j`$, each adding one. For $`q=2`$ the nonprimitive indices above 2 are powers of 2 and contribute one. At $`d=2`$ a possible factor 2 already has logarithm $`\log d`$. All primitive primes are 1 modulo $`d`$. See also [Bilu, Gun and Hong, Proposition 8.2](https://arxiv.org/abs/2108.09857).

It follows that $`J(\Phi_d(p))\ge(\log d)\log\Phi_d(p)-(\log d)^2`$. Multiplying the cyclotomic factors and using the uniform estimate above gives

```math
J(\sigma(p^{m-1}))\ge\log p\sum_{d\mid m}\varphi(d)\log d-O(m).
```

Indeed the summed error is $`O(\tau(m)(1+\log m)^2)=O(m)`$, using $`\tau(m)\le2\sqrt m`$. If $`U`$ is uniform on $`\{1,\ldots,m\}`$, the value $`m/\gcd(U,m)=d`$ has probability $`\varphi(d)/m`$. Also $`\mathbb E\log\gcd(U,m)=g(m)`$ by counting divisibility by each prime power. This evaluates the sum as $`m(\log m-g(m))`$. The estimate for $`g(m)`$ follows by summing $`\log r/(r-1)`$ up to $`\log m`$ using Mertens, and bounding the remaining sum by $`O(\sum_{r\mid m}\log r/\log m)=O(1)`$.

Finally $`\sum_{p\mid n}(a_p+1)\ll\log n`$, and $`J(k)\le(\log k)^2`$. The identity $`J(\sigma(n))=J(n)+J(k)`$ gives the stated inequality.

### The large-prime part and the mean prime size

Take $`y=X^{1/2-\delta}`$. For $`p\le y`$ with $`a_p+1\lt y^{1+\delta}`$, the total of $`a_p\log p`$ is at most $`y^{1+\delta}\vartheta(y)\ll y^{2+\delta}`$. Every remaining small prime is covered by the threshold theorem with $`\epsilon=\delta`$. If $`U`$ denotes the logarithm of the part of $`n`$ on primes at most $`y`$, that theorem gives

```math
U\le (X-U)+O_\delta(y^{-\delta/2}X+y^{2+\delta}+\log k).
```

Use $`k\le1+X`$ and the chosen value of $`y`$ to get the claimed power saving.

For the weighted mean, set $`u_p=a_p\log p/X`$ and $`\mu=\sum u_p\log p`$. Since each $`a_p+1\ll X`$, the moment inequality and the bound on $`g`$ give $`\sum u_p\log a_p\le\mu+O(\log\log X)`$. Here $`\log m-g(m)\ge0`$ by its divisor-average formula, so one may reduce its coefficient from $`a_p+1`$ to $`a_p`$. For $`s=1+1/\log X`$, put $`Z=\sum_p(\log p)/p^s\ll\log X`$, by partial summation from $`\vartheta(t)\ll t`$. The nonnegativity of relative entropy for $`(u_p)`$ against the probability distribution $`(\log p)/(Zp^s)`$ gives

```math
\sum_p u_p\log a_p
=\log X+\sum_p u_p\log(u_p/\log p)
\ge \log X-s\mu-\log Z.
```

Combining the two bounds yields $`\mu\ge\tfrac12\log X-O(\log\log X)`$.

These bounds use the amounts supplied by prime powers, in addition to the existence of the edges in the [factor graph](factor-chains.md). They permit a collection of very large primes with small reciprocal sum to absorb a large share of $`\log n`$. Controlling their return contributions to the small primes remains necessary for this route.
