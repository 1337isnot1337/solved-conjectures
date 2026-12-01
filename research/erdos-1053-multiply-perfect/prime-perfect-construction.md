# Large abundancy with a strongly connected factor-chain graph

For arbitrarily large $`n`$, the numbers $`n`$ and $`\sigma(n)`$ can have exactly the same prime divisors, their [factor-chain graph](factor-chains.md) can be strongly connected, and $`\sigma(n)/n\gg\log\log n`$ can hold at the same time. In fact one can impose exact exponent one on every odd prime up to $`y`$, where $`\log\log n\ll\log y`$. These are prime-perfect integers in the terminology of [Pollack and Pomerance](https://math.dartmouth.edu/~carlp/pperfs13.pdf). Their closure algorithm is the final step of the construction.

### A connected starting integer

List the odd primes up to $`y`$ as $`p_1,\ldots,p_m`$. Choose distinct primes $`h_1,\ldots,h_m`$ in $`(y,3y]`$. Enough exist for all large $`y`$ by the prime number theorem. For distinct primes $`b,r`$, choose a positive length $`\ell(b,r)\le r`$ for which $`r\mid 1+b+\cdots+b^{\ell(b,r)-1}`$. Take $`\ell=r`$ if $`b\equiv1\pmod r`$ and otherwise take the multiplicative order of $`b`$ modulo $`r`$. Every multiple of the chosen length works as well.

Give 2 exponent $`\ell(2,h_1)-1`$, and give each $`p_i`$ exponent one. Give $`h_i`$ an exponent one less than the least common multiple of $`2`$, $`\ell(h_i,p_i)`$, and, when $`i\lt m`$, $`\ell(h_i,h_{i+1})`$. Let $`n_0`$ be the product of these prime powers. Its graph has edges from 2 to $`h_1`$, from $`h_i`$ to $`h_{i+1}`$, and from $`h_i`$ to $`p_i`$. Every odd prime in the construction has odd exponent and sends an edge to 2. Thus $`n_0`$ is even, all its primes divide $`\sigma(n_0)`$, and its graph is strongly connected. Each exponent is $`O(y^2)`$, and $`\log n_0\ll y^3`$ by the prime number theorem.

### Closing under prime divisors

Apply Algorithm A of Pollack and Pomerance. Adjoin every missing prime divisor of the current divisor sum once and repeat. The exponent of every existing prime is preserved. If a new odd prime $`r`$ is adjoined, a prime already present has an edge to $`r`$ and $`r`$ has an edge to 2. This preserves strong connectivity at every step. The algorithm terminates because subsequent odd factors of $`r+1`$ are strictly smaller than $`r`$. The final $`n`$ and $`\sigma(n)`$ have the same prime support. Equations (2.2) and (2.3) of the cited paper give $`\log n\ll(\log n_0)^2`$.

One can also bound the size directly. Let $`Q`$ be the set of new primes at the first step. Their product divides $`\sigma(n_0)`$. Each subsequent new prime lies in the tree from some $`r\in Q`$ obtained by repeatedly adjoining the odd factors of a node plus one. Each such tree has at most $`2\log r`$ nodes by Lemma 2.1 of Pollack and Pomerance, all at most $`r`$. Since each $`r`$ divides one starting divisor sum, $`\max_{r\in Q}\log r\ll y^2\log y`$ when $`Q`$ is nonempty. Consequently

```math
\log n\le\log n_0+2\sum_{r\in Q}(\log r)^2\ll y^5\log y.
```

Every odd prime at most $`y`$ still occurs to exponent one. Mertens' product formula gives $`\sigma(n)/n\ge\prod_{2\lt p\le y}(1+1/p)\gg\log y\gg\log\log n`$. The reciprocal sum of the exact-exponent-one primes is at least $`\log\log y-O(1)`$. For sufficiently large $`y`$ this contradicts the [fourth-logarithm upper bound](reciprocal-sieve.md) that holds when the abundancy is integral. Hence the constructed numbers have nonintegral abundancy for all sufficiently large $`y`$.

This gives a limitation on a route toward Erdős #1053. Equality of prime supports, even with directed paths between every pair of primes, allows growth of the order excluded by the conjecture. A proof using factor chains needs information beyond those two properties, such as the exact valuations in the divisor sum.
