# A common exponent and the largest prime divisor

Suppose $`n=u^{m-1}>1`$ with $`u`$ squarefree, $`m\ge2`$, and $`\sigma(n)=kn`$ with $`k`$ integral. Let $`P`$ be the largest prime divisor of $`n`$ and $`X=\log n`$.

1. Uniformly in the exponent, $`k\ll\log(2m)`$. For any fixed $`A>0`$, Erdős's little-o assertion holds on this family if $`P\le X^A`$.
2. For all sufficiently large **even** $`m`$, we have $`v_2(m)\in\{1,2\}`$. Every odd prime divisor of $`m`$ is at least $`c\sqrt m/\log m`$ for an absolute $`c>0`$. In particular the odd part of $`m`$ has at most two prime factors counted with multiplicity.

The second statement has no upper bound on $`P`$. The case of prime $`m`$ has already been treated by [Zeraoulia, Section 2](https://arxiv.org/abs/2102.09941), who states that the only example is 6. The conjecture here concerns arbitrary exponent patterns. Even within the common-exponent family the first statement leaves the range of very large $`P`$ open.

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
