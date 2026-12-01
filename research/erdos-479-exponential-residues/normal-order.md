# A density-one supply of true semiprime solutions

Fix $`0<a<b<1/2`$ and choose $`0<\delta<\min(a/2,1/2-b)`$. Take an integer $`k`$ uniformly from any interval of $`X`$ consecutive integers. Count the solutions $`n=pq\in A(k)`$ with distinct odd primes in
```math
p\le X^\delta,\qquad X^a\lt q\le X^b.
```
As $`X`$ tends to infinity, for all but $`o(X)`$ of these residues the count is $`(\log(b/a)+o(1))\log\log X`$. The assertion is uniform in the position of the interval. In particular, for any $`\alpha<1/2`$ and almost every positive integer $`k`$ in the natural-density sense, the number of genuine semiprime solutions above $`k^\alpha`$ grows at least as a positive constant times $`\log\log k`$. The primes in the small range can additionally be required to exceed any fixed bound. These solutions include a large prime factor which does not divide $`k-2`$.

**Mean.** Put $`P=X^\delta`$, let $`S`$ be the sum of $`1/p`$ over the small odd primes and $`V`$ the sum of $`1/q`$ over the large primes. An event $`E_{pq}`$ is the single class $`k\equiv2^{pq}\pmod{pq}`$. Its probability in the interval is $`1/(pq)+O(1/X)`$, uniformly in the class. There are $`M\le X^{\delta+b}`$ pairs, so the mean of their indicator sum $`Z`$ is $`SV+O(M/X)`$. Mertens' theorem for primes gives $`S=\log\log X+O_\delta(1)`$ and $`V=\log(b/a)+o(1)`$.

**Variance.** For two disjoint pairs the congruences are independent up to an absolute $`O(1/X)`$ by CRT. The sum of all such rounding errors, including those in the following pairs, is $`O(M^2/X)=o(1)`$.

- Identical pairs contribute at most their mean.
- Two pairs sharing $`p`$ contribute at most $`1/(pqq')+O(1/X)`$ each to the covariance, since a compatible intersection is a single class modulo $`pqq'`$. Their total positive contribution is at most $`SV^2+o(1)`$.
- For pairs sharing $`q`$ with different $`p,p'`$, compatibility forces $`2^p\equiv2^{p'}\pmod q`$ by Fermat. Thus $`\mathrm{ord}_q(2)\le P`$. The product of all such exceptional $`q`$ divides the product of $`2^d-1`$ for $`1\le d\le P`$, whose logarithm is $`O(P^2)`$. Each exceptional prime exceeds $`X^a`$, so their sum of reciprocals is $`O(P^2/(X^a\log X))`$. The contribution is at most this quantity times $`S^2`$, plus $`o(1)`$ for rounding. It tends to zero by $`2\delta<a`$.

This gives $`\mathrm{Var}(Z)=O(\log\log X)`$ uniformly in the interval. Chebyshev's inequality, for example with deviation $`(\log\log X)^{3/4}`$, gives the result. The expected number of hits involving an exceptional $`q`$ is $`o(1)`$, so such primes can be discarded altogether for all but $`o(X)`$ residues. For each remaining hit, $`q`$ cannot divide $`k-2`$: otherwise the order of two modulo $`q`$ would divide $`p-1`$. Discarding any fixed finite set of small primes changes $`S`$ by $`O(1)`$ and the same proof applies. For the assertion about $`k^\alpha`$, take $`a>\max(\alpha,0)`$ and apply the interval assertion on dyadic intervals $`[X,2X)`$.

**Scope.** The property of having at least the displayed number of witnesses beyond $`k^\alpha`$ holds on a density-one set of input integers. The input integer still varies in the limiting assertion. There is no inference that a fixed $`A(k)`$ is infinite.
