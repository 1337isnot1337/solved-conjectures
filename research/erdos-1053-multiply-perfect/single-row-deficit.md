# How much one divisor sum must leave to the other prime powers

Let $`n>1`$ satisfy $`\sigma(n)=kn`$ with $`k`$ integral. Write $`N=\omega(n)`$. For **any** prime power $`q^a\parallel n`$, let

```math
v=n/q^a,\qquad h=\frac{v}{\gcd(v,\sigma(q^a))}.
```

Thus $`h`$ counts precisely the part, with multiplicity, of the complement that the row at $`q`$ fails to supply. Write $`\Omega`$ for the number of prime factors counted with multiplicity, $`\omega`$ for the number of distinct prime factors, and $`\log_2 x=(\log x)/(\log 2)`$. Then

```math
N\le 2+\Omega(h)+\omega(h)+\Omega(k)+\log_2(N+\omega(k)+2).
```

In particular $`\Omega(h)\ge N/2-O(\log(2N))`$ and $`k\ll\log(2+\Omega(h))`$ with absolute constants, uniformly in the chosen prime power. Along any sequence with $`k\to\infty`$,

```math
\min_{q^a\parallel n}\log(2+\Omega(h))
\ge (e^{-\gamma}-o(1))k.
```

For Erdős's problem a consequence is that $`k=o(\log\log n)`$ whenever there is a prime-power row at which $`\Omega(h)=(\log n)^{o(1)}`$, even if the missing factors themselves are very large. The general problem allows large deficits at every row.

The exact case $`h=1`$ was completely classified in 1975 by Pomerance: the possibilities are the even perfect numbers and 120, 672, and 523776. His Lemma 2.1 and his separation of rows with prime-power divisor sums give the starting point here. We retain the prime factors, with multiplicity, of the uncovered complementary factor when $`h>1`$. [Pomerance, *On multiply perfect numbers with a special property*, Theorem 1.1 and Lemma 2.1](https://math.dartmouth.edu/~carlp/PDF/paper11.pdf)

For odd perfect numbers, Chen and Chen already proved the corresponding count for the prime-power index. If $`I=\\sigma(v)/q^a`$, their Theorem 1.1 gives $`\Omega(I)+\omega(I)\ge N-\log_2 N`$. Indeed, writing $`d=\gcd(v,\sigma(q^a))`$ and $`A=\sigma(q^a)/d`$ gives $`I=kh/A`$, with $`A\mid k`$ since $`\gcd(A,h)=1`$. The separation of pure and mixed prime-power outputs, the lifting step and the divisor count in our proof are also present in that index literature. The estimate above extends this argument to arbitrary integral multipliers, even numbers, and the reduced deficit $`h`$. Broughan, Delbourgo and Zhou sharpened the odd-perfect bounds, distinguishing the Euler prime. [Chen and Chen, Theorem 1.1](https://doi.org/10.1017/S0004972712000032) · [Broughan, Delbourgo and Zhou, Lemmas 2, 6 and 7](https://www.kevinbroughan.nz/papers/chenchenformatted.pdf) · [Dris and Luca, Sections 1–2](https://arxiv.org/abs/1103.1437)

## Counting the prime-power rows

Write $`G=\sigma(q^a)`$ and $`g=\gcd(v,G)`$. The integer $`t=G/g`$ is coprime to $`h=v/g`$. Since $`q\nmid G`$, $`v_q(\sigma(v))=a+v_q(k)`$. Removing this power from $`\sigma(v)`$ leaves

```math
b=\frac{\sigma(v)}{q^{a+v_q(k)}}
=\frac{(k/q^{v_q(k)})h}{t}.
```

Thus $`t\mid k/q^{v_q(k)}`$ and $`b\mid kh`$. Each prime-power row in $`v`$ whose divisor sum has a prime factor other than $`q`$ spends at least one factor of $`b`$, with multiplicity across rows. There are at most $`\Omega(k)+\Omega(h)`$ such rows.

Among the remaining rows discard the possible base 2, and those whose base divides $`h`$. This discards at most $`1+\omega(h)`$ further rows. Each surviving odd prime $`p`$ now has $`p^e\parallel n`$, $`p^e\mid G`$, and $`\sigma(p^e)=q^j`$ for some $`j\ge1`$.

If $`q`$ is odd, $`e`$ is even and at least two by parity. Also $`q^j-1=p(1+p+\cdots+p^{e-1})`$ has valuation exactly one at $`p`$. Let $`f`$ be the order of $`q`$ modulo $`p`$. Then $`f\mid j`$ and $`v_p(q^f-1)=1`$. As $`p^e\mid G`$, $`f\mid a+1`$ and lifting the exponent gives $`e\le v_p(q^{a+1}-1)=1+v_p(a+1)`$. Thus each such $`p`$ is a distinct prime divisor of $`a+1`$. This is Pomerance's pure-power lemma in the present notation.

If $`q=2`$, a power of two for $`\sigma(p^e)`$ forces $`e=1`$ and $`p=2^j-1`$. Indeed any odd prime dividing $`e+1`$ gives a nontrivial odd divisor sum factor, and if $`4\mid e+1`$ then $`p^2+1`$ has an odd factor since it is 2 modulo eight and greater than two. The exponent $`j`$ of a Mersenne prime is itself prime, and the order of two modulo $`2^j-1`$ is $`j`$. Since $`p\mid G=2^{a+1}-1`$, we get $`j\mid a+1`$. Distinct surviving bases again give distinct prime divisors of $`a+1`$.

Finally $`\tau(a+1)\le N+\omega(k)+2`$. Indeed for every divisor $`d>1`$ of $`a+1`$ the primitive divisor theorem gives a prime in $`G`$ at which $`q`$ has order exactly $`d`$, except possibly $`d=6`$ when $`q=2`$, or $`d=2`$ when $`q`$ is Mersenne. At most one of these exceptions applies for fixed $`q`$. The primes at the other orders are distinct and divide $`kn`$. This is also Pomerance's Corollary 2.1. Since $`2^{\omega(a+1)}\le\tau(a+1)`$, the number of surviving rows is at most the logarithm to base two of $`N+\omega(k)+2`$. Adding the distinguished prime gives the asserted estimate.

The Euler product for $`k`$ is at most the product of $`(1-1/p)^{-1}`$ over the first $`N`$ primes. By Mertens' theorem and the prime number theorem this is $`(e^\gamma+o(1))\log N`$ as $`N\to\infty`$. Thus $`\Omega(k)=O(1+\log\log(3N))`$. Substituting this into the count and using $`\omega(h)\le\Omega(h)`$ gives the uniform lower bound on $`\Omega(h)`$. Taking logarithms and using the same Euler-product estimate gives the stated asymptotic.
