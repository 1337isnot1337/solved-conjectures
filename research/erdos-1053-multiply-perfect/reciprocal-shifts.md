# Reciprocal divisibility between a divisor sum and a prime shift

Let $`q`$ be an odd prime dividing $`n`$ to exponent one, write $`v=n/q`$, and suppose $`\sigma(n)=kn`$ with $`k`$ integral. Then at least one of the following holds:

1. $`v/\gcd(v,q+1)>q/2`$, or equivalently $`q^2\gcd(v,q+1)<2n`$.
2. For some $`c`$, the number $`2^{c-1}q`$ with $`q=2^c-1`$ is a unitary even perfect divisor of $`n`$. The complementary factor is an odd $`(k/2)`$-perfect integer, allowing the factor one.

Thus if $`q+1\mid v`$, the first alternative gives $`q<(2n)^{1/3}`$. This applies to each prime of exact exponent one, without hypotheses on the other exponents or on $`k`$. It excludes the [single-denominator examples with small prime powers](size-of-the-exception.md) by a uniform divisor test: in those examples $`v=(q+1)D`$ with $`D=o(q)`$ and $`q+1`$ has an odd factor.

Pomerance classified the exact divisibility case in 1975 for every exponent at the distinguished prime. The bound above also treats a complementary factor that is only partially supplied by the shift. [Pomerance, Corollary 1.1](https://math.dartmouth.edu/~carlp/PDF/paper11.pdf)

### The part of a donor left after its return from one shift

Some prime $`p\mid v`$ satisfies $`q\mid G_m(p)=(p^m-1)/(p-1)`$, with $`m=v_p(n)+1`$, since $`q\mid\sigma(n)`$ and $`q\nmid q+1`$. We claim

```math
\frac{p^{m-1}}{\gcd(p^{m-1},q+1)}>q/2
```

except when $`p=2`$ and $`q=2^m-1`$. If $`p\nmid q+1`$, this follows from $`G_m(p)<p^{m-1}p/(p-1)`$. Otherwise let $`c=v_p(q+1)`$, $`u=p^c`$. We have $`m>c`$ unless $`p=2`$ and $`q=2^m-1`$: indeed $`q\ge u-1`$ and $`q\le G_m(p)`$, and for odd $`p`$ we even have $`q\ge2u-1`$. For $`T=G_m(p)/q`$ the congruence $`T\equiv-G_c(p)\pmod u`$ gives

```math
T\ge u-G_c(p)=\frac{(p-2)u+1}{p-1}.
```

For $`p\ge5`$ this gives $`p^{m-1-c}>(p-2)q/p>q/2`$. For $`p=2`$, $`T\equiv1\pmod u`$, and $`T>1`$ outside the stated exception, giving the same conclusion. For $`p=3`$ the least possible residue $`T=(u+1)/2`$ would imply $`3^m-1=q(u+1)`$. The order of 3 modulo $`3^c+1`$ is $`2c`$: no smaller positive exponent below $`c`$ works by size, and at exponents $`c+j`$ for $`0\le j<c`$ the residue is $`-3^j`$. Thus $`2c\mid m`$ and $`u-1`$ divides $`q`$, impossible since $`u-1`$ is even. The next possible $`T`$ is at least $`(3u+1)/2`$, giving $`3^{m-1-c}>q`$.

The claimed prime power after division is a factor of $`v/\gcd(v,q+1)`$. In the exceptional case $`v_2(n)=m-1`$ and $`v_q(n)=1`$, so $`2^{m-1}q`$ is an even perfect divisor coprime to its complementary factor $`h`$. Multiplicativity gives $`2\sigma(h)=kh`$; as $`h`$ is odd, $`k`$ is even and $`\sigma(h)=(k/2)h`$.

### A valuation bound with multiplicity

For primes $`p`$ and odd $`q`$ with $`q\mid G_m(p)`$ and $`p\mid q+1`$, put $`e=v_q(G_m(p))`$ and $`c=v_p(q+1)`$. Then

```math
(e+2)c\lt m
```

unless $`p=2`$ and $`q=2^c-1`$. The bound includes unequal exponents and is attained in the integral form $`(e+2)c\le m-1`$, for example at $`(p,q,m)=(3,5,4)`$ and $`(3,11,5)`$. Bibby, Vyncke and Zelinsky’s Lemma 11 gives the case $`m=5`$ and odd $`p`$ in the form $`p^2\nmid q+1`$. [Bibby, Vyncke and Zelinsky, *On the third largest prime divisor of an odd perfect number*](https://math.colgate.edu/~integers/v115/v115.pdf#page=10)

There is also a simultaneous bound for odd $`p`$. Fix $`c\ge1`$, let $`u=p^c`$, and take any nonempty multiset of odd prime factors of $`G_m(p)`$ whose product divides $`G_m(p)`$ and whose residues modulo $`u`$ are $`1`$ or $`-1`$. If their total number with multiplicity is $`B`$, then $`(B+2)c\le m`$. The inequality is strict if all the residues are $`-1`$. Equality with positive signs occurs for $`G_3(3)=13`$ at $`c=1`$.

### Two coefficients in the factorization of a power minus one

We prove the multiset estimate for odd $`p`$ and the single-prime estimate for $`p=2`$ together. In the latter case omit Mersenne $`q`$, use $`B=e`$ copies of $`q`$, and take $`c`$ exact. If $`p=2,c=1`$, then $`q\ge5`$ and $`q^e\mid 2^m-1`$ gives $`m>e+2`$ for $`e\ge2`$. For $`e=1`$ none of the first three lengths has an eligible $`q\equiv1\pmod4`$. Thus we can use $`u\ge3`$ below.

Write the selected factors as $`q_i=b_i u+\delta_i`$ with signs $`\delta_i\in\{-1,1\}`$. For odd $`p`$, all $`b_i`$ are even and at least two. For $`p=2`$ all are the same odd $`b\ge3`$ and all signs are negative. Put $`Q=\prod_i q_i`$ and $`t=(p^m-1)/Q`$. We have $`m>c`$ by size. Write $`t=hu+\eta`$, where $`\eta=-\prod_i\delta_i`$. For odd $`p`$, $`t`$ is even, so $`h`$ is odd and positive. For $`p=2`$, $`t=1`$ is impossible: an odd prime power $`q^e=2^m-1`$ has odd $`e`$ by reduction modulo four, and for odd $`e>1`$ the integer $`(q^e+1)/(q+1)>1`$ is odd and divides $`2^m`$. Thus $`h\ge1`$ here as well.

Since $`Qt\ge(2u-1)(u-1)>u^2-1`$, we have $`m>2c`$. Expanding the product modulo $`u^2`$ now gives

```math
h\equiv-\eta\sum_i\delta_i b_i\pmod u.
```

For odd $`p`$ the two sides before reduction have opposite parity. For $`p=2`$ equality as integers could only occur for odd $`e`$ and $`h=eb`$. But then $`2^m=(bu-1)^e(ebu+1)+1`$ is divisible by $`(bu)^2`$, by its constant and linear coefficients as a polynomial in $`bu`$. This is impossible for odd $`b>1`$. Consequently $`h+\sum_i b_i\ge u`$ in both cases.

First suppose $`h\ge2`$. For a single factor the congruence gives $`h\equiv b_1\pmod u`$ and equality is excluded as above. One of $`h,b_1`$ is at least $`u+2`$ and the other at least two, so $`Qt>u^3`$. For $`B\ge2`$ put $`d=\max_i b_i`$. In the odd-base case $`h\ge3`$ and

```math
\frac{Qt}{u^{B+1}}\ge
(d-1/3)(5/3)^{B-1}(h-1/3)>Bd+h\ge u.
```

For the strict inequality start at $`B=2,d=2,h=3`$, where the left expression exceeds seven. At $`B=2`$ both slopes in $`d,h`$ exceed the respective slopes of $`2d+h`$. Increasing $`B`$ multiplies the left side by $`5/3`$ and the right side by at most $`3/2`$. For $`p=2`$ use $`(b-1/2)^B(h-1/2)>Bb+h`$ for $`b\ge3,h\ge2`$, by the same argument starting at $`B=2,b=3,h=2`$. Thus $`p^m-1>u^{B+2}`$ whenever $`h\ge2`$.

Finally take $`h=1`$. If $`t=u+1`$, the order argument at $`p^c+1`$ gives $`2c\mid m`$, so $`u-1\mid Q`$. This is impossible for odd $`p`$ by parity, and for $`p=2`$ since $`1<u-1<q`$ cannot divide $`q^e`$. If $`t=u-1`$, then $`c\mid m`$ since $`p`$ has order $`c`$ modulo $`p^c-1`$ (with $`c=1`$ immediate). Also $`Qt\ge(2u-1)^B(u-1)>u^{B+1}`$ for $`u\ge3`$, so $`m/c\ge B+2`$. For all-negative signs $`t=u-1`$ requires even $`B`$. Equality would then make $`m/c`$ even and $`u+1\mid Q`$. In the odd-base case $`u+1`$ is even and $`Q`$ odd; in the even-base case $`1<u+1<q`$ and $`Q=q^e`$. This proves strictness.

For an odd prime $`q`$ of exact exponent one that does not divide $`k`$, there is a unique prime-power row supplying $`q`$. If its odd base is $`p`$ and $`p\mid q+1`$, the shift back from $`q`$ can supply at most one third of the exponent at $`p`$. In particular an odd base of exponent one or two cannot participate in such a return. A prime can still receive its whole valuation through other bases, and a multiply perfect square has no prime of exact exponent one. The unrestricted multiplier bound remains open.
