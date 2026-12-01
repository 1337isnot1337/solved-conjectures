# The size of an exact prime power and the shift of its base

Suppose $`q`$ is an odd prime, $`q^a\parallel n`$, $`v=n/q^a`$, and $`\sigma(n)=kn`$ with $`k`$ integral. Write $`g=\gcd(v,q+1)`$. There is an absolute constant such that

```math
q^{a+v_q(k)}g\ll v,\qquad
q^{2a+v_q(k)}g\ll n,
```

unless **both** $`a`$ is odd and the exact power of two in $`n`$ has divisor sum equal to $`q`$. In the latter case $`q`$ is Mersenne. In particular, outside that exception, if $`a`$ is odd then

```math
q^{2a+v_q(k)}(q+1)\ll kn.
```

Indeed $`q+1\mid\sigma(q^a)`$ for odd $`a`$, so $`(q+1)/g\mid k`$. If $`a=1`$ the [elementary single-donor bound](reciprocal-shifts.md) already gives an explicit constant and splits off a unitary even perfect divisor in the exception. The index literature gives other estimates when the multiplier is two, including Chen and Chen’s lower bound in terms of the number of prime bases. [Chen and Chen, Theorem 1.1](https://doi.org/10.1017/S0004972712000032)

## A bound on the part supported on any selected primes

Write $`(z)_S`$ for the largest factor of $`z`$ supported on a set $`S`$ of $`s`$ primes. For every positive integer $`z`$ we have

```math
(\sigma(z))_S\ll (s+1)^2\log(2+s)\,z.
```

A row $`G_m(p)=\sigma(p^{m-1})`$ containing a factor outside $`S`$ contributes at most $`G_m(p)/2\le p^{m-1}`$ to the supported part. For all remaining bases together, the product of $`(1-1/p)^{-1}`$ is uniformly bounded by the [finite-support estimate](several-row-deficit.md#geometric-sums-supported-on-a-finite-set-of-primes). Multiplication proves the claim. In particular, for a fixed one or two selected primes the implied bound is independent of their sizes.

## Local losses in the product over donors

For each $`p^{m-1}\parallel v`$ put $`b=v_q(G_m(p))`$, $`c=\min(m-1,v_p(q+1))`$, $`u=p^c`$, and $`T=G_m(p)/q^b`$. We estimate the product of $`p^{m-1}/(uq^b)`$ from below. The factors with $`b=0`$ cost nothing. When $`c=0`$ and $`T\ge2`$, the ratio exceeds one. When $`c=0`$ and $`T=1`$, the ratio exceeds $`1-1/p`$, and the product of these lower bounds is bounded away from zero by the finite-support estimate with $`S=\{q\}`$.

Suppose $`b,c\ge1`$. Since $`q\equiv-1\pmod u`$ and $`m>c`$, we have $`T\equiv(-1)^b G_c(p)\pmod u`$. Also

```math
\frac{p^{m-1}}{uq^b}
=\frac{T}{u}\frac{1-1/p}{1-p^{-m}}.
```

If $`b`$ is even, either $`T=G_c(p)`$ or $`T\ge u+G_c(p)`$. The latter gives a ratio at least $`1-p^{-c-1}\ge1-p^{-2}`$. In the former case $`q^b=(p^m-1)/(p^c-1)`$, so $`c\mid m`$ by the gcd formula for powers minus one. If $`p`$ is odd, $`m/c`$ must be odd, since this geometric sum is odd. Its length exceeds one and its value is square. Ljunggren's theorem forces $`(p^c,m/c,q^{b/2})=(3,5,11)`$. The ratio then exceeds $`1/5`$. If $`p=2`$, $`G_c(2)=u-1\ge u/2`$ is already sufficient. [Ljunggren, Theorem 1, p. 17](https://msleziak.com/temp/Ljunggren.pdf)

If $`b`$ is odd and $`p\ge3`$, the least possible residue is $`u-G_c(p)`$. Every other value is at least $`2u-G_c(p)`$, giving a ratio at least $`2-3/p\ge1`$. At the least residue the ratio is greater than or equal to $`1-2/p`$. The next section proves that all such odd primes together have a uniformly bounded reciprocal sum. Their product of lower bounds is therefore bounded away from zero. If $`p=2`$, the least residue is one. A larger value is at least $`u+1`$, sufficient for a ratio exceeding $`1/2`$. Equality $`T=1`$ implies $`2^m-1=q^b`$ with odd $`b`$, whence $`b=1`$: if $`b>1`$ then $`(q^b+1)/(q+1)>1`$ is an odd divisor of a power of two.

Except for that Mersenne row, multiplication gives $`v\gg g q^{v_q(\sigma(v))}=g q^{a+v_q(k)}`$. In the Mersenne case with even $`a`$, write $`n=2^{m-1}q^a w`$ for odd $`w`$, so that $`g=2^{m-1}=(q+1)/2`$. Since $`\sigma(q^a)`$ is odd, $`2^{m-1}q^{a-1+v_q(k)}\mid\sigma(w)`$. The preceding supported-part bound with $`S=\{2,q\}`$ implies $`v/g=w\gg q^{a+v_q(k)}`$. This proves the assertion also in this case.

## Bounding the primes at the least negative residue

Fix $`q`$ and $`t\ge2`$. Consider primes $`p\in(t,2t]`$ with some $`m>c\ge1`$ and odd $`b\ge1`$ such that $`p^c\mid q+1`$ and

```math
p^m-1=q^b D,\qquad D=(p-2)p^c+1.
```

The number of these odd primes is $`O((\log(2t))^{13})`$ with an absolute constant. This suffices by dyadic summation, since $`\sum_{j\ge1}(j+1)^{13}2^{-j}`$ converges. We may omit $`p=3`$, whose reciprocal costs only a constant. Choose one witness per base.

Put $`A=\log(2t)`$, $`U=\log(2q)`$, and $`w=m\log p`$. Then $`A\ll U`$ and $`\log(2D)\ll A+U`$. The nonzero linear form $`m\log p-\log D-b\log q=-\log(1-p^{-m})`$ has absolute value at most $`2e^{-w}`$. The rational degree-one form of [Matveev’s theorem](https://www.mathnet.ru/eng/im314), with all coefficients $`O(w)`$, gives $`w\ll A(A+U)U\log(2+w)`$, hence $`\log(2+w)\ll1+\log U`$. Only an absolute, bounded number of logarithms occur here and below.

Now write $`B=p-2`$. The further linear form satisfies

```math
(m-c)\log p-\log B-b\log q
=\log(1+1/(Bp^c))-\log(1-p^{-m})=O(p^{-c}).
```

For any pair of distinct rows, multiply the forms by the other row's $`b`$ and subtract to cancel $`\log q`$. The result is nonzero by the valuation at the larger base: every $`B`$ is smaller than its corresponding prime. The four remaining logarithms have heights $`O(A)`$, and their coefficients have logarithmic size $`O(1+\log U)`$. Comparing Matveev's lower bound with the upper bound $`O(\max b_i)\exp(-\min_i(c_i\log p_i))`$ shows that at least one member of every pair has

```math
c_i\log p_i\ll A^4(1+\log U).
```

If there are at least three rows, choose two satisfying this bound. Each of their $`D_i`$ now has logarithmic height $`O(A^4(1+\log U))`$. Cancel $`\log q`$ from their **exact** forms $`m_i\log p_i-\log D_i-b_i\log q`$ in the same way. Nonvanishing needs a separate check because a base can divide the other denominator. In general, for distinct primes $`p_i`$ and $`1\le D_i<p_i^{m_i}`$, the positive rationals $`p_i^{m_i}/D_i`$ are multiplicatively independent. If an integral relation with coefficients $`e_i`$ held, valuations at the $`p_j`$ and the triangle inequality would give

```math
\sum_j \lvert e_j\rvert m_j\log p_j
\le \sum_i \lvert e_i\rvert \sum_j v_{p_j}(D_i)\log p_j
\le \sum_i \lvert e_i\rvert \log D_i.
```

This contradicts the strict bound on each $`D_i`$ whenever some coefficient is nonzero.

Matveev's bound for the exact eliminated form gives $`\min w_i\ll A^{10}(1+\log U)^3`$: two heights are $`O(A)`$, two are $`O(A^4(1+\log U))`$, and the logarithmic coefficient bound is $`O(1+\log U)`$. The upper bound used here is $`O(\max b_i)\exp(-\min w_i)`$. Since each row uses $`q`$, $`\log q\le\min w_i`$. It follows first that $`\log U\ll1+\log A`$ by taking logarithms and absorbing $`3\log(1+\log U)`$. Substitution gives $`U\ll A^{13}`$. Every chosen base divides $`q+1`$, so there are at most $`\log(q+1)/\log t`$ of them. This proves the dyadic estimate, including the case of at most two rows.

In Flammenkamp’s archive of 5,880 numbers with multiplier at least three, the minimum of the quotient of $`n`$ by $`q^{2a+v_q(k)}g`$ was $`4/5`$ at exponent one (451,166 rows), $`280/27`$ at larger odd exponents (44,773 rows), and $`910/9`$ at even exponents (79,285 rows). The odd-exponent Mersenne exception did not occur in this archive. These finite observations do not determine the absolute constant. [Archive description and data](https://wwwhomes.uni-bielefeld.de/achim/mpn.html)

The bound permits the missing valuations to come from many other prime powers. It does not establish the little-o estimate for the multiplier of an unrestricted multiply perfect number.
