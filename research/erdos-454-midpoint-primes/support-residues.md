# A residue restriction on every bounded-margin integral support

Let $D$ be a positive integer and let $n$ be the **last** index minimizing $p_j-Dj$. Such a minimum exists by the prime number theorem. Take a squarefree $P\mid D$ whose prime factors are below $p_n$. Set $g_P(r)$ equal to the least $e\ge1$ such that $r+e$ is coprime to $P$. Then at this index the full minimum in [Erdős #454](https://www.erdosproblems.com/454) satisfies

```math
\min_{1\le i\lt n}(p_{n+i}+p_{n-i}-2p_n)\ge g_P(p_n).
```

Indeed $p_{n-i}\ge p_n-Di$. On the right, $p_{n+i}=p_n+Di+e$ with $e\ge1$ by the last-minimizer choice and the integrality of the slope. That prime is coprime to $P$ and congruent to $p_n+e$ modulo $P$. This proves the claim at all radii, with no distribution assumption.

For $P=\prod_{p\le y}p$ and $1\le K\le y$, the fraction of reduced residue classes $r$ with $g_P(r)\le K$ is $O(K/\log(2y))$ with absolute constant. In fact odd $e$ cannot occur when $y\ge2$. For even $e$ the Chinese remainder theorem gives the fraction with $r+e$ coprime as

```math
\prod_{2\lt p\le y,\ p\nmid e}\left(1-\frac1{p-1}\right)
\ll \frac1{\log(2y)}
\prod_{p\mid e,\ p>2}\left(1+\frac1{p-2}\right).
```

Use Mertens' product estimate. The correction factors have bounded mean over positive $e\le K$: expanding the product by squarefree divisors bounds their sum by $K\prod_{p>2}(1+1/(p(p-2)))$. Sum over $e$ to obtain the assertion.

Thus a negative answer to #454 would force the last support prime at every sufficiently large slope divisible by a growing primorial into a subset of reduced residues of relative size tending to zero, whenever the primorial's factors are below that prime. For instance take $D=P$ and let $y\to\infty$. In that case $p_n>D$ for large $D$: comparison of the minimizer with index $n+1$ gives $p_{n+1}>p_n+D$ and Bertrand's postulate gives $p_{n+1}\lt2p_n$. Equivalently, proving the forward reduced-residue gaps of these support primes unbounded would suffice for #454. Equidistribution of the support primes in these varying moduli has not been established.
