# A nonintegral generalized integer forces a divergent set of missing primes

Let $M$ be the multiplicative semigroup of generalized integers in [Erdős #951](https://www.erdosproblems.com/951), including $1$. If the distinct real numbers in $M$ are at least one apart and

```math
\sum_{p\notin M}\frac1p<\infty
```

over missing ordinary primes, then every element of $M$ is an ordinary integer. In particular the conjectured count holds at **every** $x$ in this class. The hypothesis is about membership in the full semigroup, so a prime represented by a product also counts as present. For a counterexample to the eventual inequality the missing primes must have divergent reciprocal sum.

This obstruction follows already from [Ruzsa, Theorem 1 (2024)](https://doi.org/10.1556/314.2024.00002), which proves that the lower limit of the gaps is zero. The proof here also gives an exact density for pairs at a prescribed separation when the multiplier is irrational.

Write $S$ for the excluded primes and $B$ for the positive integers with no prime divisor in $S$. By multiplicative closure, $B\subseteq M$. The following arguments construct two elements of $M$ at strictly positive distance below one whenever a noninteger $\alpha>1$ belongs to $M$.

## Irrational multipliers

Put $v=\lfloor\alpha u\rfloor$. For each fixed squarefree $Q$, the pair $(u,v)$ has uniform joint distribution modulo $Q$ as $u$ ranges over the positive integers. Indeed on each fixed class $u=r+Qk$, the fractional parts of $\alpha u/Q$ are equidistributed by irrational rotation, and its partition into $Q$ equal intervals records $v$ modulo $Q$. The density for which both $u$ and $v$ avoid divisibility by a finite subset $T$ of $S$ is therefore $\prod_{p\in T}(1-1/p)^2$.

For $u\le X$, the numbers $v$ are distinct and at most $\alpha X$. The proportion lost because either $u$ or $v$ is divisible by a prime in $S$ beyond a cutoff $Y$ is at most $(1+\alpha)\sum_{p\in S,\ p>Y}1/p$, by counting multiples. The product over all $S$ is positive and this error tends to zero. More precisely, for each $0<t\le1$ the density of $u$ with $u,v\in B$ and $0<\alpha u-v<t$ is exactly $t\prod_{p\in S}(1-1/p)^2$. To see this, shorten each of the permitted residue intervals for the fractional part of $\alpha u/Q$ to its initial fraction $t$. This multiplies the finite-sieve density by $t$ and the tail bound still applies. In particular arbitrarily small positive distances occur.

## Rational multipliers

Write $\alpha=a/b$ in lowest terms, $b\ge2$. Take $j=2$ when $a,b$ are both odd and $j=1$ otherwise. Then $1\le j<b$ and $j$ is coprime to $ab$. The solutions to $au-bv=j$ form the affine progression $u=u_0+bt$, $v=v_0+at$, positive for all sufficiently large positive $t$.

For every prime $p$ there is an allowed residue of $t$ where $p$ divides neither form. When $p\mid ab$, one form is a nonzero constant modulo $p$ and the other excludes one residue. When $p\nmid ab$ and $p\ge3$, at most two residues are excluded. When $p=2$ divides neither coefficient, our even choice of $j$ makes the forbidden residues equal. Thus for any finite part of $S$ the good residues have positive product density, and the infinite local product stays positive since the excluded fraction at $p$ is at most $2/p$. As above, injectivity and the upper bounds $O_{a,b}(X)$ for the two forms at $t\le X$ bound the tail loss by $O_{a,b}(\sum_{p\in S,\ p>Y}1/p)+o(1)$. There are infinitely many pairs in $B$, giving distance $j/b$ between $\alpha u$ and $v$.

Finally, for an integer system the independent generators at most $x$ have linearly independent prime valuation vectors over $\mathbb Q$. Clearing a dependence would give two equal generalized integers from different exponent tuples. All their prime coordinates lie below or at $x$, whence their number is at most $\pi(x)$. This last rank argument is Erdős's integer case. The original problem imposes no ordinary-prime membership hypothesis.
