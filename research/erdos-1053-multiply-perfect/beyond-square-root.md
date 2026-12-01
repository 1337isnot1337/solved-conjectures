# Large prime factors beyond the square root of the logarithm

Let $`\sigma(n)=kn`$ with $`k`$ integral, put $`X=\log n`$ and let $`a_p=v_p(n)`$. There are absolute constants $`c_1,c_2,c_3>0`$ such that for all sufficiently large $`X`$ the threshold

```math
y=\sqrt X\exp\!\left(c_1\frac{\log X}{\log\log X}\right)
```

satisfies

```math
\sum_{q>y}a_q\log q\ge
\left(\frac12-O\!\left(\exp\left(-c_3\frac{\log X}{\log\log X}\right)\right)\right)X,
\qquad
\frac1X\sum_p a_p(\log p)^2
\ge \frac12\log X+c_2\frac{\log X}{\log\log X}.
```

These estimates strengthen the [elementary threshold and moment bounds](where-large-exponents-go.md). The input that moves the threshold beyond the square root is the uniform valuation bound in [Bilu, Gun and Hong, Theorem 1.4](https://arxiv.org/pdf/2108.09857). Their proof of Theorem 1.2 already bounds the contribution from primitive primes below a moving threshold to force a large prime. Here we keep that contribution separate for every cyclotomic factor and sum it over all divisor indices and all prime powers in a multiply perfect number.

### A uniform estimate at one cyclotomic index

Set $`f(t)=\log t/\log\log t`$ for $`t\ge e^e`$, and write $`u_{\le y}`$ for the part of $`u`$ supported on primes at most $`y`$. Fix $`b=10^{-4}`$. Uniformly in the prime $`p`$ and all sufficiently large integers $`d`$, put $`Y_d=d\exp(b f(d))`$. Then

```math
\log\big((\Phi_d(p))_{\le Y_d}\big)
\ll e^{-b f(d)}\varphi(d)\log p.
```

Indeed, a primitive prime $`q`$ dividing $`\Phi_d(p)`$ is 1 modulo $`d`$, so $`d\lt q\le Y_d`$ allows at most $`Y_d/d`$ possibilities. The rational case of Bilu, Gun and Hong's Theorem 1.4, with height $`\log p`$, gives for $`q\ge\exp(80000)`$

```math
v_q(p^d-1)\le q\exp(-0.002 f(q))\log p\max(1,\log d).
```

Since $`f`$ is increasing here, the total logarithmic contribution of these primitive primes is at most

```math
\frac{Y_d^2}{d}e^{-0.002 f(d)}\log p\log d\log Y_d.
```

The nonprimitive part of $`\Phi_d(p)`$ has logarithm at most $`\log d`$ for $`d>2`$. Now $`\varphi(d)\gg d/\log\log d`$ and $`2b-0.002\lt-b`$, so the powers of $`\log d`$ are absorbed by the spare exponential factor. This proves the estimate. All size thresholds here are asymptotic.

### Summing small-prime contributions over divisor indices

For large $`y`$, put $`D=y\exp(-b f(y)/2)`$ and $`M=y\exp(-b f(y)/4)`$. When $`d\ge D`$, we have $`Y_d\ge y`$ because $`f(D)/f(y)\to1`$. If $`m\ge M`$, the indices $`d\mid m`$ with $`d\lt D`$ have small total totient weight. In fact, for $`M\le m\le y^2`$ let $`U`$ be uniform modulo $`m`$. The proportion in question is $`\Pr(\gcd(U,m)>m/D)`$. For every $`m\ge2`$,

```math
\mathbb E\sqrt{\gcd(U,m)}
\le \sum_{e\mid m}e^{-1/2}
\le \prod_{r\mid m}(1-r^{-1/2})^{-1}
\le \exp(O(\sqrt{\log(2m)})),
```

where the product runs over primes. The first inequality sums $`\sqrt e`$ over the divisors $`e`$ of the gcd, each of which occurs with probability $`1/e`$. For the last one, the logarithm of the product is $`O(\sum_{r\mid m}r^{-1/2})`$. Sum over all integers up to $`\log(2m)`$, then use that at most $`\log m/\log 2`$ primes divide $`m`$ to bound the rest. Markov's inequality gives

```math
\frac1m\sum_{\substack{d\mid m\\ d\lt D}}\varphi(d)
\le (D/m)^{1/2}\exp(O(\sqrt{\log(2m)}))
\ll e^{-b f(y)/16}.
```

Here $`\log(m/D)\ge b f(y)/4`$ and $`\sqrt{\log(2m)}=o(f(y))`$ throughout this range. Use $`\log\Phi_d(p)=\varphi(d)\log p+O(1)`$ on these indices, and the preceding cyclotomic estimate on the others. Since $`\tau(m)\le2\sqrt m`$, summing shows that the part of $`\sigma(p^{m-1})`$ on primes at most $`y`$ has logarithm at most $`O(m\log p\,e^{-b f(y)/16})`$. For $`m>y^2`$, the elementary smooth-part bound with $`\epsilon=1`$ already gives this estimate. Thus it holds for every $`m\ge M`$, uniformly in the base.

Write $`F(y)=X^{-1}\sum_{p\le y}a_p\log p`$. For any $`z\ge2`$, the contribution from bases at most $`z`$ with $`a_p+1\lt M`$ is at most $`M\vartheta(z)\ll Mz`$. The remaining bases at most $`z`$ send all but an $`O(e^{-b f(y)/16})`$ fraction of their logarithmic weight above $`y`$. The equality $`\sigma(n)=kn`$ therefore gives

```math
F(z)+F(y)\le 1+O\!\left(e^{-b f(y)/16}
             +\frac{Mz+\log k}{X}\right).
```

Take $`z=y=\sqrt X\exp(c_1 f(X))`$ with $`c_1=b/32`$. Then $`f(y)/f(X)\to1/2`$ and $`My/X=\exp((2c_1-b/8+o(1))f(X))`$ is exponentially small in the same scale. Finally $`k\le1+X`$. This proves the first bound.

### The logarithmic moment

Let $`J(u)=\sum_qv_q(u)(\log q)^2`$. For all sufficiently large $`d`$, the uniform estimate at one index implies

```math
J(\Phi_d(p))\ge \varphi(d)\log p\left(\log d+\frac b2 f(d)\right)-O(\log d).
```

Indeed the part above $`Y_d`$ contributes at least its logarithmic weight times $`\log Y_d`$, and $`e^{-bf(d)}\log Y_d=o(f(d))`$. The absolute error in approximating the total logarithmic weight by $`\varphi(d)\log p`$ is $`O(1)`$.

Extend $`f`$ by zero below $`e^e`$. Using the elementary bound at all smaller indices and increasing an absolute constant covers them with an error $`O(\varphi(d)\log p+ (1+\log d)^2)`$ per small index. There are only a fixed finite number of such indices. If $`m`$ is large, the [divisor-average identity](where-large-exponents-go.md#the-logarithmic-moment) for $`g(m)=\mathbb E\log\gcd(U,m)`$ gives

```math
\sum_{d\mid m}\varphi(d) f(d)
\ge \frac{m}{\log\log m}\big(\log m-g(m)-O(1)\big).
```

This follows term by term for $`d\ge e^e`$, using $`\log\log d\le\log\log m`$ and bounding the missing small logarithms by a constant per unit weight. Summing the cyclotomic inequalities and using $`g(m)\ll1+\log\log(3m)`$ now yields, with an absolute constant $`c>0`$, for every $`m\ge2`$,

```math
J(\sigma(p^{m-1}))\ge (m-1)\log p\,
   \big(\log(m-1)+c f(m)-O(1+\log\log(3m))\big).
```

Here the finitely many small indices cost $`O(\log p)`$ in addition to $`O(\tau(m)(1+\log m)^2)=O(m)`$ for each row, which the error absorbs. The change from $`m`$ to $`m-1`$ in the main term uses its positivity for all sufficiently large $`m`$.

Use $`u_p=a_p\log p/X`$ for $`p\mid n`$, and $`\mu=J(n)/X`$. Since $`m=a_p+1\ll X`$, we have $`f(m)\ge\log a_p/(\log\log X+O(1))-O(1)`$. The row inequality, additivity of $`J`$ and $`J(k)\le(\log k)^2`$ give

```math
\mu\ge \left(1+\frac{c'}{\log\log X}\right)
              \sum_{p\mid n}u_p\log a_p-O(\log\log X)
```

for a constant $`c'>0`$. The [relative entropy estimate](where-large-exponents-go.md#the-large-prime-part-and-the-mean-prime-size) gives $`\sum u_p\log a_p\ge\log X-(1+1/\log X)\mu-O(\log\log X)`$. Substitution and division by $`2+c'/\log\log X+O(1/\log X)`$ prove the second bound after reducing $`c_2`$.

The estimates constrain how the logarithm of a multiply perfect number is distributed among its prime factors. A prime with a very large logarithm can contribute heavily to these estimates while adding very little to the reciprocal sum that controls the multiplier. The unrestricted growth of the multiplier remains open.
