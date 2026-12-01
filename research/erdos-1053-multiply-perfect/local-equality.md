# Matching the proposed multiplier at every core prime

The [one-exceptional-prime construction](one-exceptional-prime.md) makes all but one valuation inequality hold. A multiply perfect number satisfies a stronger condition at a prime dividing its core. Once one fixes the proposed integer multiplier $`k`$, the valuations on the two sides of $`\sigma(n)=kn`$ must agree.

**Proposition.** Fix a positive integer $`B`$ and $`0<\theta<1`$. Let $`H(k)\ge1`$ satisfy $`\log H(k)=o(k)`$. For every sufficiently large integer $`k`$ there exist an integer $`m`$ and a prime $`q>n^\theta`$, with $`n=mq`$, having the following properties:

```math
\gcd(m,q)=1,\qquad 0\lt k-\frac{\sigma(n)}n\lt e^{-H(k)},
\qquad \frac{k}{\log\log n}\longrightarrow e^\gamma.
```

The reduced denominator of $`\sigma(n)/n`$ is $`q`$. Writing $`\sigma(n)/n=u/q`$ in lowest terms gives $`m^B\mid u-kq`$. At every prime $`p\mid m`$ one therefore has **exactly** $`v_p(\sigma(n))=v_p(kn)`$. The only failed divisibility test among primes dividing $`n`$ is at $`q`$. The assertion does not prescribe the prime factors of $`\sigma(n)`$ outside $`n`$.

### A core coprime to its divisor sum

Take $`S=2H(k)+2\log k`$. Choose a prime $`\ell`$ between $`V`$ and $`2V`$ with $`V=\lceil k^2+10S\rceil`$. Then $`\log\ell=o(k)`$. For each integer $`j`$ form

```math
C_j=\prod_{p\le j,\ p\not\equiv1\pmod\ell}p^{\ell-1}.
```

Every prime divisor $`t`$ of $`\sigma(p^{\ell-1})`$ must satisfy $`t\equiv1\pmod\ell`$ for these bases. Indeed $`t\ne p`$. If $`p\equiv1\pmod t`$, the geometric sum gives $`t=\ell`$, contradicting the choice of $`p`$. Otherwise $`p`$ has order $`\ell`$ modulo $`t`$. This also covers $`p=\ell`$. Consequently $`\gcd(C_j,\sigma(C_j))=1`$. The property persists after adjoining any further fresh prime outside the excluded class to exponent $`\ell-1`$.

For $`\log j`$ between fixed positive multiples of $`k`$, Mertens' product estimate gives $`I(C_j)=(e^\gamma+o(1))\log j`$ uniformly, where $`I(v)=\sigma(v)/v`$. The reciprocal sum of the excluded primes is at most the sum over the integers $`1+t\ell`$ for $`1\le t\le j/\ell`$, which is $`O((1+\log j)/\ell)=o(1)`$. The log loss from the finite exponents is $`O(\sum_{b\ge2} b^{-\ell})=o(1)`$. Moreover $`\log C_j\sim(\ell-1)j`$: the excluded primes have total logarithm $`O((1+j/\ell)\log j)=o(j)`$, and the prime number theorem gives the unrestricted total.

Choose the first $`y`$ with $`I(C_y)\ge k`$. Evaluating the preceding bounds at $`j`$ near $`\exp(e^{-\gamma}k/2)`$ and $`\exp(2e^{-\gamma}k)`$ brackets the crossing. Its multiplicative jump is at most $`1+1/(y-1)`$. Therefore for $`m=C_{y-1}`$ we have $`k\sim e^\gamma\log y`$, $`\log m\sim(\ell-1)y`$, and $`0<r=k/I(m)-1\le1/(y-1)`$.

### Tuning the real error within the coprime family

While $`s=\log(1/r)<S`$ put $`x=1/r`$. Choose a prime $`p`$ in $`[2x,3x]`$ outside the class 1 modulo $`\ell`$. The prime number theorem gives at least $`x/(2\log x)`$ primes there for large $`x`$. At most $`1+x/\ell`$ integers in the interval are excluded, and $`\ell\ge 10S>10\log x`$. This ensures a choice uniformly. The prime is fresh. It starts beyond the initial core, and the calculation below puts the lower endpoint of the next interval strictly above it.

Adjoin $`p^{\ell-1}`$ to $`m`$. Write its abundancy as $`1+v`$ where $`1/p\le v<1/(p-1)`$. For large $`x`$, $`0<v<r`$ since $`p\ge2x`$. The new positive relative shortfall is $`r'=(r-v)/(1+v)`$. From $`p\le3/r`$ one obtains both $`r'\le 2r/3`$ and $`r'<2/p`$. Thus the process terminates in $`O(1+S)`$ steps and all the primes used are distinct. Since $`\log p\le S+\log 3`$ on each step, the added logarithmic size is $`O(\ell(1+S)^2)=\exp(o(k))=o(y)`$. The final core satisfies

```math
\log m\sim(\ell-1)y,\qquad \gcd(m,\sigma(m))=1,
\qquad 1/m\le k-I(m)\le k e^{-S}\lt e^{-H(k)}.
```

### Enforcing the local equalities

Let $`w=\sigma(m)`$ and $`d=km-w`$. Both are coprime to $`m`$. Choose the unique residue $`a`$ between 0 and $`m^{B+1}-1`$ satisfying $`ad\equiv w\pmod{m^{B+1}}`$. Then $`a`$ is a unit and $`a\equiv-1\pmod m`$. Choose a fixed integer $`t>\max(B+1,2,\theta/(1-\theta))`$. Linnik's theorem supplies a prime $`q`$ in the class $`m^t+a`$ modulo $`m^{t+1}`$, with $`q\ll m^{(t+1)L}`$ for an absolute $`L`$. The chosen representative is below the modulus, so $`q\ge m^t`$, $`q>km`$ and $`q>(mq)^\theta`$ for large $`k`$. [Least-prime theorem](https://www.impan.pl/shop/publication/transaction/download/product/83078)

For $`n=mq`$ the reduced numerator is $`u=w(q+1)/m`$, since $`q>w`$. The construction gives

```math
u-kq=(w-dq)/m\equiv0\pmod{m^B}.
```

The increment $`I(m)/q`$ is less than $`1/m`$, so the strictly positive real error stays below $`e^{-H(k)}`$. For each $`p\mid m`$, $`v_p(m)=\ell-1>\log_2 k`$ for large $`k`$. Hence $`Bv_p(m)>v_p(k)`$, and congruence gives $`v_p(u)=v_p(kq)=v_p(k)`$. Since $`\sigma(n)=mu`$, this proves the required exact equality. Finally $`\log\log n=\log y+\log(\ell-1)+O_{B,\theta}(1)+o(1)\sim\log y`$. This proves the limiting constant.

This construction tests a proposed proof strategy. It shows that an argument which discards the largest prime cannot deduce the desired upper bound merely from very accurate real approximation and exact local valuations at all other primes of the integer. An argument using divisors of the remaining geometric sums outside the support still has information not captured by these tests.
