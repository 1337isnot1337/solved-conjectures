# A common exponent and the largest prime divisor

Suppose $`n=u^{m-1}>1`$ with $`u`$ squarefree, $`m\ge2`$, and $`\sigma(n)=kn`$ with $`k`$ integral. Let $`P`$ be the largest prime divisor of $`n`$ and $`X=\log n`$.

1. Erdős’s little-o assertion holds for **every odd length** $`m`$, with arbitrary largest prime. Uniformly in the exponent, $`k\ll\log(2m)`$. For any fixed $`A>0`$, Erdős's little-o assertion holds on this family if $`P\le X^A`$.
2. For all sufficiently large **even** $`m`$, we have $`v_2(m)\in\{1,2\}`$. Every odd prime divisor of $`m`$ is at least $`c\sqrt m/\log m`$ for an absolute $`c>0`$. In particular the odd part of $`m`$ has at most two prime factors counted with multiplicity. For even $`m`$ we also have $`k\ll\log\log(3P)`$, with an absolute constant.

The second statement has no upper bound on $`P`$. The case of prime $`m`$ has already been treated by [Paseman's 2016 argument](https://mathoverflow.net/a/227569) and [Zeraoulia, 2021 version, Section 2](https://arxiv.org/pdf/2102.09941v1), which give 6 as the only example. The conjecture here concerns arbitrary exponent patterns. For even lengths the case of very large $`P`$ remains open.

### Bounding the number of bases

If $`q\mid n`$, some $`p\mid n`$ has $`q\mid\sigma(p^{m-1})`$. Either $`q\mid m`$, if $`p\equiv1\pmod q`$, or the order of $`p`$ modulo $`q`$ is a nontrivial divisor of both $`m`$ and $`q-1`$. In particular no prime below the least prime divisor of $`m`$ divides $`n`$.

For each prime $`r\mid m`$, every $`q\mid n`$ congruent to 1 modulo $`r`$ contributes at least $`v_r(m)`$ to $`v_r(\sigma(n))`$. This is lifting the exponent, including the lower bound at 2 since $`q`$ is then odd. Thus the number of such $`q`$ is at most $`(m-1)\mathbf1_{r\mid n}+v_r(k)`$. The support alternatives just proved give

```math
N=\omega(n)\le \omega(m)+(m-1)\omega(\gcd(m,n))+\Omega(k)
\ll m\log(2m)+\log(2k).
```

Here $`\Omega`$ counts factors with multiplicity. For $`N`$ distinct primes, their reciprocals above $`N+2`$ sum to at most one, and Mertens' theorem applies below $`N+2`$. The Euler product gives $`k\ll\log(3+N)`$. Substituting the displayed upper bound and absorbing $`O(\log(3+\log(2k)))`$ proves $`k\ll\log(2m)`$.

### Multiple copies of the largest prime

We use $`m`$ sufficiently large throughout. There is a prime divisor of $`\Phi_m(p)`$ exceeding $`m`$ for every prime $`p`$, by the primitive divisor theorem, or by the uniform result proved on $`\Phi_m(p)`$ in [Bilu, Gun and Hong, Section 9](https://arxiv.org/pdf/2108.09857). Such a prime divides $`kn`$. Also $`k\lt P`$, since the Euler product for $`k`$ is strictly less than the telescoping product $`\prod_{j=2}^P j/(j-1)=P`$. Consequently $`P>m`$.

Put $`g=\gcd(m,P-1)`$. Let $`S`$ consist of primes $`p\mid n`$ with $`p\lt P`$ and $`p^g\equiv1\pmod P`$. These are all the contributors at $`P`$. None has order one, since $`1\lt p\lt P`$. Their valuations are $`b_p=v_P(p^g-1)`$ with no lifting from $`m`$. If $`d`$ is the exact order of $`p`$, then $`P^{b_p}\mid\Phi_d(p)`$ and $`d\mid g`$, so the uniform estimate $`\log\Phi_d(p)=\varphi(d)\log p+O(1)`$ gives

```math
b_p\le\varphi(g)+O(1)\le\varphi(m)+O(1).
```

Let $`S_2`$ be those contributors with $`b_p\ge2`$. All products of two primes from $`S_2`$, allowing equality and ignoring the order, are distinct positive integers below $`P^2`$. They are $`g`$-th roots of unity modulo $`P^2`$. Therefore $`|S_2|(|S_2|+1)/2\le g`$. Apply the [simultaneous valuation bound](simultaneous-valuations.md) to $`S_2`$, whose base logarithms sum to at most $`\sqrt{2g}\log P`$. After its largest contributor is removed the valuations in $`S_2`$ sum to $`O(\sqrt g\log(2g))`$. The other contributors each give one. Hence

```math
m-1=v_P(kn)\le |S|+\varphi(g)+O(\sqrt g\log(2g)).
```

This inequality retains the number of actual prime representatives in the subgroup of $`g`$-th roots, in addition to its size.

### Consequences for even lengths

For even $`m`$, $`g`$ is even. The roots come in pairs $`x,P-x`$. At most one representative in each pair is an odd prime, and the prime 2 accounts for at most one extra representative overall. Thus $`|S|\le g/2+1`$. The inequality at $`P`$ implies

```math
\frac12-\frac{\varphi(m)}m\ll\frac{\log(2m)}{\sqrt m}.
```

For each odd prime divisor $`r`$ of $`m`$ the left side is at least $`1/(2r)`$. This gives the stated lower bound on $`r`$. Three such factors with multiplicity would already have product greater than $`m`$ when $`m`$ is sufficiently large.

Moreover every odd base contributes at least $`v_2(m)`$ to the valuation at 2. If $`v_2(m)\ge3`$, there are at most $`(m-1+v_2(k))/3`$ odd bases. Since $`k\ll\log(2m)`$, substituting this count and $`\varphi(g)\le m/2`$ into the inequality at $`P`$ yields $`m\le(5/6+o(1))m`$, a contradiction. This proves the remaining restriction on the even lengths.

### When the largest prime is polynomial in the logarithm of the number

For each fixed $`\eta>0`$, a multiplicative subgroup $`H`$ modulo a prime $`P`$ of size $`g\ge P^\eta`$ has $`o_\eta(g)`$ prime representatives in $`[1,P-1]`$ as $`P\to\infty`$. The estimate follows from the exponential sum theorem of [Bourgain, Glibichuk and Konyagin](https://doi.org/10.1112/S0024610706022721). The theorem gives $`O_\eta(gP^{-\nu})`$ for every nontrivial additive character sum on $`H`$ for some $`\nu=\nu(\eta)>0`$. For fixed $`d`$ coprime to $`P`$, representatives divisible by $`d`$ correspond to members of the coset $`d^{-1}H`$ in $`[1,(P-1)/d]`$. Completing the interval by the finite Fourier transform gives $`g/d+O_\eta(1+gP^{-\nu}\log P)`$, since the normalized sum of the absolute Fourier coefficients of an interval is $`O(\log P)`$. Sieve against the finitely many primes up to a fixed $`B`$ by inclusion-exclusion, including the possible representatives equal to those primes as exceptions. The limiting upper proportion is at most $`\prod_{r\le B}(1-1/r)`$ over primes $`r`$. Let $`B`$ tend to infinity.

Suppose now that $`k\ge c_0\log X`$ on a sequence with $`X\to\infty`$ and $`P\le X^A`$. The bound $`k\ll\log(2m)`$ gives $`m\ge X^\delta`$ for some fixed $`\delta>0`$. The least prime divisor $`r`$ of $`m`$ is bounded along this sequence: all primes below $`r`$ are absent from $`n`$, but by the Euler product and Mertens' theorem a near-maximal multiplier allows only $`O_{c_0}(1)`$ missing reciprocal sum below $`X`$. Prime divisors of $`n`$ above $`X`$ contribute at most $`1/\log X`$. Thus $`\varphi(g)\le\varphi(m)\le(1-c_1)m`$ for a fixed $`c_1>0`$. The inequality at $`P`$ forces $`|S|\gg m`$ and hence $`g\gg m`$. In particular $`g\ge P^\eta`$ for some fixed $`\eta>0`$. The subgroup prime count gives $`|S|=o(g)=o(m)`$, contradicting the lower bound.

### Bounding the multiplier by the largest prime for even lengths

Write $`m=2^j s`$ with $`s`$ odd. For large even $`m`$ the shape restriction just proved gives $`j\le2`$ and at most two odd prime factors, each $`r\gg\sqrt m/\log m`$. Also $`N\le m+O(1+\log k)\ll m`$ by the valuation at 2. Call a prime divisor $`q`$ exceptional here if $`q=2`$, if $`q\mid s`$, or if $`q\equiv1\pmod r`$ for at least one prime $`r\mid s`$. For any one such $`r`$, the reciprocal sum over the last class in $`u`$ is at most $`(1+\log(2N))/r`$: order its members as $`1+jr`$ with strictly increasing $`j`$. Thus the total reciprocal sum of the exceptional primes is bounded by an absolute constant.

Let $`C`$ be the product of the other prime divisors of $`n`$. For each $`q\mid C`$ the valuation at $`q`$ in $`\sigma(p^{m-1})`$ equals its valuation in $`\sigma(p^{2^j-1})`$ for every base $`p`$. Indeed their quotient is a geometric sum of length $`s`$ in base $`p^{2^j}`$. A prime factor of that sum must divide $`s`$ or have an order with a prime divisor $`r\mid s`$ dividing $`q-1`$. Therefore

```math
C^{m-1}\mid \sigma(u^{2^j-1}),\qquad
(m-1)\log C\le(2^j-1)\log u+\log k\ll m\log P.
```

The second step uses monotonicity of abundancy in each exponent and $`\log u\le N\log P`$. It follows that $`C\le P^{O(1)}`$. Splitting the prime factors of $`C`$ at $`\max(3,\log(2C))`$ and applying Mertens' theorem below the split bounds their Euler product by $`O(1+\log\log(3C))`$. The exceptional primes cost only a bounded factor. Consequently $`k\ll\log\log(3P)`$ for all even lengths, absorbing bounded $`m`$ by $`k\ll\log(2m)`$. On a near-maximal sequence of this form one needs $`P\ge\exp(X^\delta)`$ for some fixed $`\delta>0`$.

### A restriction at odd lengths on a putative counterexample

Suppose $`m`$ is odd and $`k\ge c_0\log X`$ along an unbounded sequence. The [sieve for the product of the distinct orders](prime-orders-and-shifts.md#when-the-product-of-the-distinct-odd-orders-is-controlled) gives $`\varphi(m)/m\ll_{c_0}1/L`$ with $`L=\log\log X`$. Hence the largest-prime inequality forces $`g=m`$, and all but $`O_{c_0}(m/L)`$ elements of the subgroup are represented by primes of $`u`$ smaller than $`P`$.

Put $`R=\log u`$. There are at most $`\sqrt{2m}`$ such representatives up to $`\sqrt P`$, since their unordered pairs with repetition give distinct products below $`P`$ in the same subgroup. It follows that

```math
R\ge (1/2-O_{c_0}(1/L))m\log P.
```

On the other hand, take any prime power $`r^\nu\parallel m`$. For $`q\ne r`$ outside the class 1 modulo $`r`$, the quotient of $`\sigma(p^{m-1})`$ by $`\sigma(p^{m/r^\nu-1})`$ is free of $`q`$: it is a geometric sum of length $`r^\nu`$ in base $`p^{m/r^\nu}`$. Therefore the $`(m-1)`$-st power of the product of those $`q\mid u`$ divides $`\sigma(u^{m/r^\nu-1})`$. Its logarithm is at most $`(m/r^\nu-1)R+\log k`$. The number of bases in the class 1 modulo $`r`$ is at most $`(m-1+v_r(k))/\nu`$ by lifting, and the possible base $`r`$ adds at most $`\log P`$. Rearranging gives

```math
(1-r^{-\nu})R\le
 \left(1+\frac{m-1+v_r(k)}\nu\right)\log P+\frac{\log k}{m-1}.
```

If $`\nu\ge3`$, then $`r\ge3`$ and the upper bound on $`R/(m\log P)`$ is at most $`1/[3(1-1/27)]+o(1)\lt1/2`$. Thus on this sequence all sufficiently large odd lengths are **cubefree**. If $`r^2\mid m`$ for primes $`r\to\infty`$, the two bounds further give $`R\sim(m/2)\log P`$. For each fixed $`\epsilon>0`$, all but $`o(m)`$ members of the subgroup then have prime representatives dividing $`u`$ in $`(\sqrt P,P^{1/2+\epsilon}]`$. Indeed almost all representatives already exceed $`\sqrt P`$, and a positive proportion above the upper endpoint would contradict the estimate for $`R`$.

### Cosets of roots of unity exclude the odd-length case

In fact the little-o conjecture holds for every odd common length, without a restriction on $`P`$. The further ingredient is the ordinary integer sum of the least positive representatives of a coset.

For large odd $`m`$ the group at $`P`$ always has order $`g=m`$. Otherwise $`g\le m/3`$, contradicting the [largest-prime inequality](#multiple-copies-of-the-largest-prime) since $`|S|+\varphi(g)\le2g`$. Write $`s`$ and $`r`$ for the smallest and largest prime factors of $`m`$, respectively. Then

```math
\frac1s\le \frac{\varphi(m)}m+
 O\!\left(\frac1r+\frac{\log(2m)}{\sqrt m}\right).
```

To see this, let $`H`$ be the group of $`m`$-th roots modulo $`P`$. Each coset in $`H`$ of its subgroup of order $`s`$ has $`s`$ representatives in $`[1,P-1]`$ whose sum is $`jP`$ for some integer $`1\le j\le s-1`$, by the geometric sum in the field. If all representatives were 1 modulo $`r`$, then $`j\equiv s\pmod r`$ because $`P\equiv1\pmod m`$. This is impossible since $`1\le s-j\lt r`$. At least $`m/s`$ elements of $`H`$ are therefore outside that residue class.

At most $`\varphi(m)+O(\sqrt m\log(2m))`$ elements of $`H`$ lie outside $`S`$ by the largest-prime inequality. Of the elements of $`S`$, at most $`\sqrt{2m}`$ have representative at most $`\sqrt P`$ by the pair-product count. The prime $`r`$ itself costs at most one. For the remaining representatives outside the class 1 modulo $`r`$, their product has logarithm at most $`R/r+\log k/(m-1)`$, where $`R=\log u`$: their $`(m-1)`$-st powers divide $`\sigma(u^{m/r-1})`$ by the preceding quotient argument. The bound on $`R`$ from that argument gives $`R\ll m\log P`$ uniformly, using $`r\ge3`$ and $`k\ll\log(2m)`$. Each representative in this last group has logarithm exceeding $`(\log P)/2`$, so there are $`O(m/r+1)`$ of them. Combining the counts proves the inequality.

Suppose $`k\ge c_0\log X`$ on an unbounded sequence. Then $`m\to\infty`$ by $`k\ll\log(2m)`$, and $`s`$ is bounded because all primes below $`s`$ are missing and their reciprocal sum is bounded in terms of $`c_0`$. The [shifted-prime sieve](prime-orders-and-shifts.md#keeping-track-of-a-growing-set-of-orders) forces $`\sum_{\ell\mid m}1/\ell\to\infty`$ over prime divisors, since $`n`$ is square. Thus $`\varphi(m)/m\to0`$ and $`r\to\infty`$. The right side of the coset inequality tends to zero while the left side is bounded below. This proves the claim for odd common lengths.
