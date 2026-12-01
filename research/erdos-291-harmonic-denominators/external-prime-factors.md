# Large prime factors supply almost all of a harmonic numerator

Write $`H_n=u_n/d_n`$ in lowest terms and let $`E_n`$ be the product of the prime powers in $`u_n`$ whose bases exceed $`n`$, with their full multiplicities. Then
```math
\sum_{n\le X}\log\frac{u_n}{E_n}\ll X^{5/3}\log(2X).
```
In particular, for each fixed $`\epsilon>0`$ the relation
```math
\log E_n=\log L_n+O(n^{2/3+\epsilon})
```
holds on a set of natural density one. Only $`O(X^{2/3}\log(2X))`$ indices $`n\le X`$ have no prime factor of $`u_n`$ greater than $`n`$.

This concerns the source of new bad digits in [Erdős 291](README.md). Almost every integer $`n`$ is a nonterminal bad digit for some prime $`p>n+1`$. Such a prime causes denominator cancellation on $`[np,(n+1)p)`$ and its dilates by powers of $`p`$. Its size relative to $`n`$ determines where the new intervals land.

## The primes that can occur below the index

Let $`S(X)`$ be the union of the prime divisors of the denominator shortfalls $`q_n`$ for $`n\le X`$. Then
```math
|S(X)|\ll X^{2/3}/\log(2X).
```
There are this many primes up to $`X^{2/3}`$ by the elementary upper bound for the prime counting function. Above this cutoff a cancellation prime has exponent one in $`L_n`$. It divides $`u_d`$ for $`d=\lfloor n/p\rfloor\le X^{1/3}`$ by [Shiu’s leading-digit criterion](https://arxiv.org/pdf/1607.02863#page=2). The product of all candidate numerators has logarithm $`O(X^{2/3})`$, since $`u_d\le L_dH_d`$ and $`\log u_d=O(d)`$. Every prime here costs at least $`(2/3)\log X`$ in that product.

Two consequences follow. First, $`\log\mathop{\mathrm{lcm}}_{n\le X}q_n\ll X^{2/3}`$, since the largest power contributed by each prime is at most $`X`$. Hence $`\log u_n=\log L_n+O(n^{2/3})`$ for all large $`n`$, using $`u_n=L_nH_n/q_n`$. Second, whenever $`p\le n`$ divides $`u_n`$, that prime belongs to $`S(X)`$: it divides $`L_n`$ and is absent from the reduced denominator.

## Controlling arbitrarily high valuations

Fix any prime $`p`$. If $`p^j`$ divides both $`u_m`$ and $`u_n`$ with $`1\le m<n\le X`$, then $`v_p(H_n-H_m)\ge j`$. Write the nonzero difference as $`A/B`$ using $`B=\prod_{i=m+1}^n i`$. The positive integer $`A`$ is at most $`(n-m)X^{n-m-1}\le X^{n-m}`$. Consequently
```math
n-m\ge\frac{j\log p}{\log X}.
```
At most $`1+X\log X/(j\log p)`$ indices through $`X`$ can have $`p^j\mid u_n`$. The height bound forces $`j\le C X/\log p`$ whenever any such index occurs. Summing over $`j`$ gives, uniformly in $`p`$,
```math
\sum_{n\le X} v_p(u_n)\log p\ll X\log^2(2X).
```
This argument needs no bound on an individual positive harmonic valuation beyond the numerator height.

Every prime contributing to $`u_n/E_n`$ belongs to $`S(X)`$. Multiplying the uniform estimate by the bound for $`|S(X)|`$ gives the asserted aggregate bound. Markov's inequality on dyadic blocks now gives $`\log(u_n/E_n)\le n^{2/3+\epsilon}`$ at natural density one. The prime number theorem gives $`\log L_n\sim n`$. On a block $`[X,2X]`$ each $`E_n=1`$ therefore costs $`\gg X`$ in the aggregate bound, proving the exceptional count after dyadic summation.

## Consequences and the remaining gap

The additional exclusion of indices for which $`n+1`$ is prime costs a set of density zero. At every remaining index with $`E_n>1`$, each prime dividing $`E_n`$ generates a nonterminal root. In fact there are $`\gg \log Y/(\log\log Y)^2`$ distinct primes up to $`Y`$ with a nonterminal root for sufficiently large $`Y`$. To see this, sum $`\log E_n`$ over $`X<n\le2X`$ with $`n+1`$ composite. The total is $`\gg X^2`$. Each contributing prime is at most $`e^{C'X}`$ and supplies at most $`O(X\log^2 X)`$ by the valuation estimate. Take $`X=(\log Y)/C'`$.

Even a numerator with a single enormous prime factor can generate very little logarithmic cancellation weight. The argument controls the mass $`\sum v_p(u_n)\log p`$ of the prime factors. A proof of full denominator equality still needs control of their positions in $`[np^a,(n+1)p^a)`$.
