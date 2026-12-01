# Unequal exponent successors dividing the one at the largest prime

Write $`m_p=v_p(n)+1`$, $`P=\max\{p:p\mid n\}`$, $`M=m_P`$, $`u=\prod_{p\mid n}p`$, $`R=\log u`$, and $`X=\log n`$. Suppose $`\sigma(n)=kn`$ with $`k`$ integral, $`M`$ odd, and every $`m_p`$ divides $`M`$. Write $`r`$ for the largest prime factor of $`M`$ and $`r^\nu\parallel M`$. The exponents at the smaller primes may vary.

**Theorem.** Fix $`c>0`$ and $`0<\epsilon<1`$. On any unbounded sequence under these hypotheses with $`k\ge c\log X`$, we must have $`r\to\infty`$ and

```math
R\gg_{c,\epsilon}M r^{\nu-\epsilon}\log P,
\qquad \omega(n)\gg_{c,\epsilon}M r^{\nu-\epsilon}.
```

In particular the Erdős limit holds throughout this family if $`\omega(n)=O(Mr^{1-\delta})`$ for any fixed $`\delta>0`$. A second sufficient condition is that every quotient $`M/m_p`$ stay bounded. More generally it suffices that $`\max_{p\mid n}(M/m_p)=o(r^\nu)`$ whenever $`r\to\infty`$.

## Orders at the largest prime

The number $`n`$ is square. The [shifted-prime sieve](prime-orders-and-shifts.md#when-the-product-of-the-distinct-odd-orders-is-controlled) applied to the prime factors of $`M`$ gives $`\varphi(M)/M\ll_c1/(\log\log X)`$. Here $`M=m_P\le1+X/\log 2`$ and every prime factor of an exponent successor divides $`M`$. In particular $`M,r\to\infty`$ and $`\log k=O_c(M)`$ by the Euler-product bound $`k\ll\log X`$. The smallest prime factor $`s`$ of $`M`$ stays bounded in terms of $`c`$. Indeed all primes below it are absent from $`n`$: any such prime appearing in a divisor sum would divide its length or have a nontrivial order dividing both that length and its own predecessor. Near-maximal abundancy permits only bounded missing prime reciprocal sum below $`X`$.

The [primitive-divisor argument](common-exponent.md#multiple-copies-of-the-largest-prime) applied to $`\Phi_M(P)`$ gives $`P>M`$ for large $`M`$. Put $`g=\gcd(M,P-1)`$. Let $`S`$ consist of the actual base primes whose divisor sums contribute to the valuation at $`P`$. Each representative in $`S`$ is below $`P`$, and has order modulo $`P`$ dividing its own length and $`g`$. Its valuation equals $`v_P(p^g-1)`$ because $`P>M`$. Thus the same [pair-product and simultaneous-valuation bounds](common-exponent.md#multiple-copies-of-the-largest-prime) give

```math
M-1\le |S|+\varphi(g)+O(\sqrt g\log(2g)).
```

A proper divisor $`g`$ of the odd integer $`M`$ is at most $`M/3`$, so $`g=M`$. All but $`o(M)`$ of the elements of the group $`H`$ of $`M`$-th roots are represented by primes in $`S`$. At most $`\sqrt{2M}`$ of these primes are at most $`\sqrt P`$, since their unordered pair-products with repetition are distinct positive integers below $`P`$ representing elements of $`H`$.

## Many cosets consist entirely of elements of high order

Let $`H_s`$ be the subgroup of order $`s`$. Choose a coset uniformly in $`H/H_s`$, a cyclic group of order $`b=M/s`$. Its order in the quotient has the same distribution as $`b/\gcd(t,b)`$ for $`t`$ uniform modulo $`b`$. With probability bounded below in terms of $`\epsilon`$ we have $`\gcd(t,b)\le r^\epsilon`$.

Indeed, put $`z=r^{\epsilon/4}`$. The probability that no prime divisor of $`b`$ above $`z`$ divides $`t`$ is at least $`\prod_{z<\ell\le r}(1-1/\ell)\gg_\epsilon1`$, by Mertens' theorem over primes. Conditional on this event the divisibility conditions at smaller primes retain their original distribution by the Chinese remainder theorem. The expected logarithm of the part of $`\gcd(t,b)`$ supported at those primes is at most $`\sum_{\ell\le z}(\log\ell)/(\ell-1)=\log z+O(1)`$. Markov's inequality now gives conditional probability at least one half for the desired upper bound when $`r`$ is large.

It follows that at least $`c_\epsilon M/s`$ cosets have every element of order at least $`M/(s r^\epsilon)`$, since the order of an element is at least its order in the quotient. In each such coset some least positive representative is outside the class 1 modulo $`r`$. Otherwise the sum of the representatives would be $`jP`$ with $`1\le j\le s-1`$ and $`j\equiv s\pmod r`$, impossible for $`r\ge s`$. The sum vanishes modulo $`P`$ by the geometric sum in each coset. Discard the $`o(M)`$ missing representatives, those below $`\sqrt P`$, and the prime $`r`$ itself. Since $`s`$ is bounded, there remain $`\gg_{c,\epsilon}M`$ distinct primes $`q\mid n`$ satisfying

```math
q>\sqrt P,\qquad q\ne r,\qquad q\not\equiv1\pmod r,
\qquad m_q\ge M/(s r^\epsilon).
```

The last inequality uses that these primes actually contribute at $`P`$. Their order there divides their own exponent successor.

## The available input at those primes

Set $`d=M/r^\nu`$. For every base $`p`$, its geometric sum divides the geometric sum of length $`M`$ in that base. The quotient of the length-$`M`$ sum by the length-$`d`$ sum is a geometric sum of prime-power length $`r^\nu`$ in base $`p^d`$. Its prime divisors are either $`r`$ or 1 modulo $`r`$, by the elementary order argument. Therefore

```math
\prod_{\substack{q\mid n,\ q\ne r\\q\not\equiv1\bmod r}}q^{m_q-1}
\ \mid\ \sigma(u^{d-1}),
\qquad
\log\sigma(u^{d-1})\le(d-1)R+\log k+\log\zeta(2).
```

The upper bound uses $`\prod_{p\mid n}(1-1/p)^{-1}\le k\zeta(2)`$, since every $`m_p\ge2`$. The qualifying cosets give a lower bound $`\gg_{c,\epsilon}M^2r^{-\epsilon}\log P`$ on the logarithm on the left. This dominates $`\log k=O_c(M)`$. Hence $`R\gg_{c,\epsilon}M r^{\nu-\epsilon}\log P`$, as claimed. The bound for the number of bases follows from $`R\le\omega(n)\log P`$.

To see the assertion about the quotients, let $`T=\max_p M/m_p=o(r^\nu)`$. For large $`r`$ every $`m_p`$ is then greater than $`M/r^\nu`$ and so is divisible by $`r`$. Every base in the class 1 modulo $`r`$ uses at least one copy of $`r`$ in $`\sigma(n)`$. There are at most $`M-1+v_r(k)=O_c(M)`$ such bases. The prime $`r`$ itself adds at most $`\log P`$ to $`R`$. All other bases have exponent at least $`M/T-1`$ and are covered by the last displayed divisibility. Comparing their logarithmic contribution to $`R`$ gives

```math
R\le O_c(M\log P)+\frac{(M/r^\nu)R+O(\log(2k))}{M/T-1}.
```

As $`T/r^\nu\to0`$ and $`M/T\to\infty`$ under this assumption, the term proportional to $`R`$ is absorbed. This contradicts the lower bound since $`r^{\nu-\epsilon}\to\infty`$.

A largest prime whose exponent successor does not contain the orders of the other donors can have suppliers outside $`H`$. The subgroup count above does not control those suppliers. Even when all lengths divide $`M`$, the full problem permits more than $`M r^{1-o(1)}`$ primes and many small lengths.
