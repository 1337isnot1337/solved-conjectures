# Divisor sums and large exponents in a residue class

Suppose $`\sigma(n)=kn`$ with $`k`$ an integer, and set $`X=\log n`$ and $`L=\log\log X`$. Write $`a_p=v_p(n)`$ for every prime, including $`a_p=0`$ for primes absent from $`n`$. Fix $`d\ge2`$ and put $`g=\varphi(d)`$.

**Theorem.** Suppose that, along a sequence with $`X\to\infty`$, the primes $`p\mid n`$ satisfying $`d\mid a_p+1`$ have reciprocal sum at least $`\alpha L`$, for some fixed $`0\lt\alpha\le1`$. For any fixed $`0\lt\beta\lt\alpha`$ put $`Y=\exp((\log X)^\beta)`$. Then for every fixed $`A\ge0`$,

```math
\sum_{\substack{q\le Y,\ q\equiv1\pmod d\\v_q(n)\le Y^A}}\frac1q
\ll_{d,\alpha,\beta,A}1.
```

Thus the primes up to $`Y`$ congruent to 1 modulo $`d`$ with $`v_q(n)>Y^A`$ have reciprocal sum $`(\beta/g)L+O_{d,\alpha,\beta,A}(1)`$. This counts missing primes among the exceptions. The hypothesis concerns divisibility of exponent successors at any primes, with no congruence condition on those primes.

### Proof

Let $`D=\{p\mid n:d\mid a_p+1\}`$. Primes above $`X`$ contribute at most $`\log n/(X\log X)`$ to its reciprocal sum. Let $`R`$ be the set of primes in the displayed sum and $`H=\sum_{q\in R}1/q`$. A prime in $`D`$ that has multiplicative order $`d`$ modulo some $`q\in R`$ contributes at least one factor $`q`$ to $`\sigma(n)`$. Consequently, at most $`B=Y^{A+1}+\log k/\log 2`$ primes in $`D`$ meet any of these residue classes.

Use the [uniform upper sieve](reciprocal-sieve.md#uniform-upper-sieve) with a fixed integer $`K`$ large enough in terms of $`d,A`$, and put $`U=Y^K`$. We may take $`K>A+1`$. Then $`B\ll U`$ for large $`n`$, since $`k\le 1+\log n`$. For $`U\le t\le X`$, the sieve limit $`t^{1/K}`$ includes all of $`R`$. Remove the zero residue at every sieving prime and the $`g`$ residues of order $`d`$ at all members of $`R`$ larger than $`2(g+1)`$. The count on $`(t,2t]`$ of primes in $`D`$ that avoid the forbidden order classes is

```math
\ll_d \frac{t}{\log t}\,K e^{-gH}+O_d(\sqrt t).
```

The omitted small moduli affect only the constant. Summing over dyadic intervals from $`U`$ to $`X`$ gives a reciprocal sum $`\ll_{d,A} e^{-gH}(1+\log(\log X/\log U))+O_d(1)`$ for these primes. The at most $`B`$ exceptional primes above $`U`$ contribute at most $`B/U`$ in total. All primes up to $`U`$ contribute at most $`\log\log U+O(1)=\beta L+O_{d,A}(1)`$. We conclude that

```math
(\alpha-\beta)L\le O_{d,A}(1)+O_{d,A}(e^{-gH}L).
```

Since the left side grows with $`L`$, this bounds $`H`$ uniformly. Mertens' theorem for the fixed progression 1 modulo $`d`$ gives the assertion about the complementary primes.

### A consequence for a putative counterexample

If $`k\ge c\log\log n`$, the reciprocal sum over all divisors that are prime is at least $`L-O_c(1)`$. Suppose some fixed positive fraction of $`L`$ comes from primes whose $`a_p+1`$ has a prime factor at most a fixed $`B_0`$. By the pigeonhole principle, after passage to a subsequence, one fixed prime $`d\le B_0`$ satisfies the hypothesis. In this case the reciprocal sum of primes with $`a_q>q^A`$ is at least a positive multiple of $`L`$ for **each** fixed $`A`$. The same $`d`$ works for all $`A`$. The theorem gives a stronger uniform threshold $`Y^A`$ throughout an explicit range of primes.

For example, if the reciprocal mass of primes with $`a_q>q^A`$ is $`o(L)`$ for some fixed $`A`$, no fixed bound on the least prime divisor of $`a_p+1`$ can capture a positive fraction of $`L`$. The obstruction that remains is either widespread large exponents or exponent successors with arbitrarily large least prime factors. Neither alternative yet contradicts the size of $`n`$. The method uses the forbidden-root sieve in [Yu's paper](https://doi.org/10.5281/zenodo.24714397) and the [valuation count above](reciprocal-sieve.md).
