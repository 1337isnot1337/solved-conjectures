# The size of the exceptional prime

If $`p^b\parallel n`$ and $`n\mid\sigma(n)`$, multiplicativity and $`p\nmid\sigma(p^b)`$ give $`p^b\mid\sigma(n/p^b)`$. Hence $`p^{2b}\le n(1+\log n)`$, by the elementary bound for abundancy. This immediately excludes the very large final primes in the two approximation constructions. The following test addresses that limitation.

**Proposition.** For some absolute $`\eta>0`$, there are infinitely many $`n`$ satisfying all three assertions:

1. Every prime power dividing $`n`$ is at most $`n^{1/2-\eta}`$.
2. The reduced denominator of $`I(n)=\sigma(n)/n`$ is a single prime. It is the largest prime divisor of $`n`$.
3. Along the constructed sequence $`I(n)/\log\log n\to e^\gamma`$.

The construction does not prescribe the real distance from $`I(n)`$ to an integer.

**Proof.** Take an integer $`y`$ tending to infinity and a prime $`\ell`$ between $`y`$ and $`2y`$. Put $`a=\ell-1`$, $`D=2^\ell-1`$, and let $`J`$ be the odd part of the least common multiple of the integers from 1 to $`y`$. The prime number theorem gives $`\log J\sim y`$. Every prime divisor of $`D`$ has the order of 2 equal to $`\ell`$ modulo that prime, so exceeds $`y`$. Thus $`2,J,D`$ are pairwise coprime.

Choose a prime $`q`$ in the simultaneous classes

```math
q\equiv 2^a-1\pmod{2^{a+1}},\qquad
q\equiv-1\pmod J,\qquad
q\equiv1\pmod D.
```

The Chinese remainder theorem gives a unit modulo $`2^{a+1}JD`$, whose logarithm is $`O(y)`$. Linnik's theorem therefore permits $`\log q\le C y`$ for some absolute $`C`$. Also $`q+1`$ is a multiple of $`2^aJ`$ and has 2-adic valuation exactly $`a`$. Write $`q+1=2^a v`$ with $`v`$ odd. We have $`\gcd(q+1,D)=1`$ since $`D`$ is odd and $`q+1\equiv2\pmod D`$. [Least-prime bound](https://www.impan.pl/shop/publication/transaction/download/product/83078)

Set $`n=q(q+1)D`$. The three displayed factors are pairwise coprime for large $`y`$, since $`q\ge2^aJ-1>D`$. Cancellation gives the exact identity

```math
I(n)=\frac{\sigma(v)\sigma(D)}q.
```

Both numerator factors are less than $`q`$. In fact $`\sigma(v)\le (q+1)(1+\log(q+1))/2^a=o(q)`$ and $`\sigma(D)\le D(1+\log D)=O(2^a y)=o(q)`$ by $`J\mid v`$. The prime $`q`$ therefore survives in the denominator. Every prime power in $`D`$ is less than $`q`$. Since $`q+1`$ has both an odd prime divisor and an even divisor, every prime power dividing it is at most $`(q+1)/2`$. Thus $`q`$ is the largest of all the prime powers dividing $`n`$.

There is an absolute $`c>0`$ such that $`\log D\ge c\log q`$, from $`\ell\ge y`$ and the upper bound on $`\log q`$. Consequently $`q\le n^{1/(2+c)}`$. This gives the first assertion with $`\eta=1/2-1/(2+c)`$.

Finally $`q+1`$ contains the full least common multiple up to $`y`$, including its 2-part for large $`y`$. By monotonicity of abundancy under divisibility, $`I(n)\ge(e^\gamma+o(1))\log y`$. Here $`\log n\asymp y`$, so $`\log\log n=\log y+O(1)`$. For completeness, the matching upper bound follows by using Mertens' product on primes up to $`\log n`$ and bounding the reciprocal sum of prime factors above $`\log n`$ by $`1/\log\log n`$. This proves the limit.

The identity also pinpoints the failed incoming divisibility at $`q`$. Each of the two available factors is smaller than that prime, even though their product and the overall size bound leave room for it. Any argument for the original conjecture must use the arithmetic of such individual contributions or another global consequence of exact integrality.
