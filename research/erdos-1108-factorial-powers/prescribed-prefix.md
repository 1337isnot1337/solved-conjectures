# Counting powerful completions of a prescribed factorial prefix

**Theorem.** Fix any pattern of inclusion or exclusion for $1!,\ldots,M!$, where $1\le M\le N$. Among the $2^{N-M}$ ways of choosing the remaining terms through $N!$, the proportion with a powerful sum is

```math
\ll \frac{\log(2M)}{\log(2N)}
```

with an absolute implied constant. In particular, even after fixing any least index and any finite subsequent prefix, the proportion tends to zero. This is a bound on the number of completions. An infinite exceptional family, including one with just one further factorial per completion, is compatible with it.

Give each free factorial digit independently the values zero and one with probability $1/2$. We will find a prime occurring exactly once with high probability. Every such test at $p$ is settled once all indices below $2p$ have been exposed.

## Distribution of a random factorial block

For an odd prime $p$ take $d$ consecutive factorials at indices in $[1,p-1]$. The greatest probability of any specified sum modulo $p$, even after addition of a fixed constant, is at most

```math
1/p+O(d^{-7/6}).
```

Indeed, Theorem 1 of Garaev, Luca and Shparlinski with parameter two gives $O(d^{10/3})$ solutions of the equation that two factorials sum to the same residue as two other factorials in the block (ordered choices with repeats). Each of the sixteen sign patterns in a signed four-term zero relation has at most this many solutions. By additive character orthogonality, its count is bounded by the mean fourth power of the absolute factorial exponential sum, which equals the two-against-two count. Apply the finite-field Halász inequality with relation order two and parameter $d/160$. It bounds the largest atom of a random signed sum by $1/p+O(d^{10/3}/d^{9/2})+e^{-d/160}$. Independent binary digits give an affine translate and rescaling of that law since $p$ is odd. Small $d$ can be absorbed into the absolute constant. [Garaev, Luca and Shparlinski, Theorem 1](https://arxiv.org/pdf/math/0403424) · [Finite-field Halász inequality, Theorem 2.1](https://arxiv.org/pdf/1910.03619)

For a block of length at least $p/3$ in that range, the probability at **each** residue is $1/p+O(p^{-7/6})$, now with a two-sided error. Split the block into two consecutive pieces of comparable size, with laws $\mu,\nu$. With $u$ the uniform law, $`\|\mu-u\|_2^2=\sum_x\mu(x)^2-1/p\le\|\mu\|_\infty-1/p\ll p^{-7/6}`$ for the unnormalized counting norm, and likewise for $\nu$. The error at each residue of their convolution is at most $`\|\mu-u\|_2\|\nu-u\|_2`$ by Cauchy–Schwarz. Any further independent summands preserve these bounds by averaging.

## Detecting valuation one

Write $B_j=\lceil e^{j^2}\rceil$. Use only complete blocks of free digits $B_j,\dots,B_{j+1}-1$ with $B_j>M$ and $B_{j+1}\le N$. Within one block use odd primes $2B_j\le p<B_{j+1}/2$. All probabilities below are conditional on arbitrary digits before $B_j$, with uniform constants. Denote the final sum by $S$.

* The free digits from $B_j$ through $p-1$ give a block of length at least $p/2$. Thus $\Pr(p\mid S)=1/p+O(p^{-7/6})$. Later terms vanish modulo $p$.
* After conditioning on the digits through $p-1$, if $p\mid S$, the remaining test modulo $p^2$ is one residue condition modulo $p$. The coefficients $(p+i)!/p$ for $1\le i<p$ are congruent to $(p-1)!i!$ modulo $p$, and all terms of index at least $2p$ vanish modulo $p^2$. The atom bound on the independent block gives $\Pr(p^2\mid S)\ll p^{-2}$. Thus the probability of $v_p(S)=1$ differs from $1/p$ by $O(p^{-7/6})$.
* For selected primes $p<q$, condition on all digits of indices below $p$. The event $p\mid S$ is already fixed. The $q-p$ free digits from $p$ through $q-1$ give one residue test modulo $q$. Hence the probability that both valuations equal one is at most
```math
(1/p+O(p^{-7/6}))(1/q+O((q-p)^{-7/6})),
```
where one may take positive constants in the upper bound.

## Summing the error

Let $s_j$ be the sum of $1/p$ over selected primes of block $j$. Mertens' estimate for the prime harmonic sum gives $s_j\ll 1/j$ (also directly by partial summation of Chebyshev's upper bound). Thus $\sum_j s_j^2<\infty$. The single-prime errors are summable, and the $1/q$ part of the pair bound contributes $O(\sum_j s_j^2)$ over all within-block pairs. For the other part it suffices to show

```math
\sum_{p\lt q\ {\rm primes}}\frac{1}{p(q-p)^{7/6}}<\infty.
```

For $q>2p$, summing over all integers $q>2p$ costs $O(p^{-1/6})$ before the factor $1/p$. For $p<q\le2p$, sum over $Y\le p<2Y$ with $Y$ dyadic. Ford's uniform upper bound for prime pairs of even gap $d=q-p$ gives a contribution

```math
\ll \frac{1}{(\log Y)^2}\sum_{d\le2Y}d^{-7/6}\frac{d}{\varphi(d)}
\ll \frac{1}{(\log Y)^2}.
```

The last series converges by partial summation using $\sum_{d\le y}d/\varphi(d)\ll y$, as in the [powerful-start argument](powerful-starts.md). This is summable over the dyadic scales. The prime 2 contributes a finite amount separately. [Ford, Corollary 2.6](https://ford126.web.illinois.edu/sieve2023.pdf)

By the first two terms of inclusion-exclusion, the conditional probability of detecting a valuation one in block $j$ is at least $s_j-e_j$, where the nonnegative errors just bounded have $\sum_j e_j=O(1)$ uniformly in the prefix. The event is determined by the end of the block, so the probability of avoiding detection in all selected blocks is at most $\exp(-\sum_j s_j+O(1))$ by successive conditioning.

The gaps $[B_j/2,2B_j]$ discarded around boundaries have total reciprocal-prime weight $O(\sum_j 1/j^2)=O(1)$ by Chebyshev's estimate. The first and last incomplete blocks together cost $O(1)$ as the reciprocal prime weight of any whole block is bounded. Therefore the retained weight is at least $\log\log(2N)-\log\log(2M)-O(1)$ by Mertens' theorem. This proves the stated bound.

**Why this does not establish finiteness.** For fixed $M$, the permissible upper bound on the number of completions still grows exponentially with $N$. The argument counts free choices; it cannot force a valuation-one prime for a particular prescribed infinite sequence of choices.
