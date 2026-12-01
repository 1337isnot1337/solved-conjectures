# Which primes could witness that a sum is not powerful?

Fix a nonempty prefix of value $C>0$ and a real number $1<b<3/2$. For **every** sufficiently large largest index $N$, at least $2^{N-o(N)}$ distinct completions $S$ containing $N!$ satisfy
```math
v_p(S)=v_p(C)\qquad\text{for every prime }p\le N^b .
```
For the prefix $1!$ this means **no** prime at most $N^b$ divides the completed integer. In particular, a proof that all sufficiently large sums have some prime of valuation one cannot uniformly bound its witness by $N^b$. This conclusion concerns ordinary finite sums; it does not assert that any of these integers is powerful.

## Concentration on a free factorial block

For a block of $d$ consecutive factorials at indices in $[1,p-1]$, with independent fair binary coefficients, the largest probability of a residue modulo the odd prime $p$ is at most
```math
1/p+O_k(d^{-\gamma}),\qquad \gamma=3/2-1/(k+1).
```
Here $k\ge2$ is any fixed integer. The argument in the [prescribed-prefix proof](prescribed-prefix.md) works at relation order $k$: the factorial $`2k`$th moment is $O_k(d^{2k-1+1/(k+1)})$, and dominates each signed zero-relation count by character orthogonality. The finite-field Halász inequality with parameter $d/(80k)$ divides the relation count by a constant times $d^{2k+1/2}$, up to an exponentially small extra term. Each coefficient is nonzero; the inequality's restrictions hold for all sufficiently large $d$ and a larger constant absorbs smaller $d$. [Garaev, Luca and Shparlinski, Theorem 1](https://arxiv.org/pdf/math/0403424) · [Finite-field Halász inequality, Theorem 2.1](https://arxiv.org/pdf/1910.03619)

## Finite sums with no new small prime divisor

Take $k$ with $\gamma>b$. Put $H=\lfloor\sqrt{\log N}\rfloor$ and $Q=(H+2)!$. We have $Q=N^{o(1)}$, so we can take $m=2+Q\lfloor N/(Q\log N)\rfloor\sim N/\log N$. Every integer $m,m+1,\ldots,m+H$ is composite, since $m+i$ is divisible by $2+i$. Prescribe zero digits between the fixed prefix and $m$, prescribe digit one at $N$, and take all digits from $m$ to $N-1$ independently and fairly. For fixed $p\mid C$ and large $N$, $v_p(m!)>v_p(C)$. All valuations at primes below $m$ therefore agree with $C$.

For $m<p\le N$ use the free block of length $p-m$ before $p$. For $N<p\le N^b$ use the entire free block of length $N-m$, with the final $N!$ a fixed shift. The union bound and the concentration estimate give
```math
\Pr(\exists p\in(m,N^b]:p\mid S)
\le \sum_{m\lt p\le N^b}\frac1p
+O_k\!\left(\sum_{d>H}d^{-\gamma}
+N^b(N-m)^{-\gamma}\right)
=\log b+o(1).
```
The prime harmonic sum follows from Mertens' theorem and $\log m\sim\log N$. Since $\log b<1$, a positive proportion of the $2^{N-m}$ free choices succeeds. Different choices give distinct positive integers: each factorial exceeds the sum of all smaller positive-index factorials. This proves the lower bound.

## An infinite branch and the limitation of local divisibility tests

There is also an elementary construction requiring no concentration estimate. Delay new digits until an index $T$ larger than the prefix length and all prime divisors of $C$, with $v_p(T!)>v_p(C)$ at those divisors. Assign an arbitrary binary digit at every index $n\ge T$ except indices $p-1$ for prime $p$. At $n=p-1$ choose a digit keeping the running sum nonzero modulo $p$. This is always possible: the two allowed residues differ by the nonzero $(p-1)!$, and later terms are multiples of $p$. Primes at most $T$ retain their valuations. Thus the resulting infinite factorial series, which converges modulo every positive integer, has the valuation of $C$ at every prime. The unrestricted digits include infinitely many indices. In particular there are uncountably many such branches with infinite support.

Finite certificates based on valuations at fixed primes can consequently miss infinite branches, even though the original question concerns only finite sums. The finite construction above places a quantitative lower bound on the range of primes needed to exclude actual completions. Square residuosity at unit primes is an additional condition for the perfect-power part of the problem.
