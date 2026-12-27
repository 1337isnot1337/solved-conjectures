# Independent integer bases in the problems of Chow and Yu

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3551)

[Chow and Yu, On a conjecture of Velani](https://arxiv.org/abs/2610.28839v2) proved Velani’s conjecture. In [§1.4.1](https://arxiv.org/pdf/2610.28839v2#page=5) they predict that multiplicative independence can replace the prime base and coprimality hypotheses throughout. We prove this prediction. The same estimate also gives the nonmonotone and central limit statements of [§§1.4.3–4](https://arxiv.org/pdf/2610.28839v2#page=5).

Let $`p,q\ge2`$ be integers with $`\log p/\log q\notin\mathbb Q`$. For example, $`p=12`$ and $`q=18`$ are allowed. In dimension $`d\ge1`$ let

```math
x=\sum_{j\ge1}q^{-j}\xi_j,\qquad \mu=\mathrm{law}(x),
```

with independent identically distributed digits of positive weights on an affinely spanning subset of $`\{0,\ldots,q-1\}^d`$. The norm $`|\,\cdot\,|`$ is the supremum norm, $`\|\,\cdot\,\|`$ denotes distance to the integer lattice and $`\widehat\mu(t)=\int e^{2\pi i t\cdot x}\,d\mu(x)`$.

## Results

**Visits.** Fix any centers $`y_k\in\mathbb T^d`$ and radii $`0\le r_k\le1/4`$. If $`\sum_k r_k^d=\infty`$ then for $`\mu`$-almost every $`x`$,

```math
\#\{1\le k\le N:\|p^k x-y_k\|\lt r_k\}
\sim\sum_{k\le N}(2r_k)^d .
```

If the series converges there are almost surely finitely many visits. Taking $`y_k=0`$ and capping any larger radii at $`1/4`$ in the divergent case gives [Theorem 1.4](https://arxiv.org/pdf/2610.28839v2#page=2) for every approximation function, without monotonicity. For convergence the cap affects at most finitely many terms.

**Fourier sums.** For every $`(q,m)`$-good function $`F`$ in the [sense of Chow and Yu](https://arxiv.org/pdf/2610.28839v2#page=12), for some $`c>0`$ and all sufficiently large $`X`$,

```math
\sup_{t\in\mathbb N,\ 1\le t\le X^2}
\sum_{X\lt k\le2X} F(p^k t)\ll X^{-c/\log\log X}.
```

In particular, for any $`0\ne a\in\mathbb Z^d`$ and $`\sigma>0`$ we have $`\sum_{k\ge1}|\widehat\mu(p^k a)|^\sigma\lt\infty`$. This gives [Theorem 1.6 and Corollary 1.7](https://arxiv.org/pdf/2610.28839v2#page=4).

**Orbit sums.** Take $`d=1`$. For a real Lipschitz function $`f`$ on the circle, subtract its Lebesgue integral and use the centered function in

```math
S_N(x)=\sum_{k=0}^{N-1}f(p^kx),\qquad
\sigma_f^2=\int_{\mathbb T} f^2+2\sum_{h\ge1}\int_{\mathbb T} f(z)f(p^h z)\,dz .
```

If $`\sigma_f>0`$, the distribution function of $`S_N/(\sigma_f\sqrt N)`$ under $`\mu`$ differs uniformly from the standard normal distribution function by $`O(N^{-c/\log\log N})`$ for some $`c>0`$. This includes all the real $`C^1`$ observables in [§1.4.4](https://arxiv.org/pdf/2610.28839v2#page=6). For zero variance, $`S_N/\sqrt N\to0`$ in $`L^2(\mu)`$.

In both cases, $`S_N(x)=O_x(\sqrt N\log^2(N+2))`$ almost surely. This last assertion holds also for every centered continuous function with Fourier coefficients $`O((1+|j|)^{-\alpha})`$ for some $`\alpha>1`$. For complex-valued functions apply this last bound to the real and imaginary parts, as in [the almost sure estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/LIMIT.md#2-almost-sure-estimates). After division by $`N`$ this yields [Theorem 1.8](https://arxiv.org/pdf/2610.28839v2#page=5) and [Theorem 6.1](https://arxiv.org/pdf/2610.28839v2#page=29).

## Proof

1. [The digit estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/DIGITS.md) controls frequencies $`p^k(a+p^h b)/q^\ell`$ even when the shift $`h`$ is large and the prefix length $`\ell`$ is arbitrary. Chow and Yu exploit long runs of constant digits. With common factors, successive shifts can accumulate zeros. We move each observed window by exactly the number of full powers of $`q`$ dividing its shifted prefix. Grouping the shifts according to a prime that attains the minimum valuation ratio gives bounded multiplicity of the observed words.
2. [Fourier estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/FOURIER.md) convert the marks to Fourier decay, prove the good-function assertion and give bounds on sums of conditional first and second moments. The estimates keep the two frequencies of a product together, so the length of the gap between the two times can vary up to any fixed power of the scale.
3. [Counting visits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/TARGETS.md) compares nearby pairs with Lebesgue measure. For distant pairs we condition on the first digits needed to approximate the earlier visit. The later error is summable over scales after weighting by the earlier mass. The resulting variance bound for smooth counts gives the asserted asymptotic even for arbitrarily slow divergence.
4. [Orbit sums and normal comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/LIMIT.md) use the same conditional estimates on blocks separated by short gaps. We choose block lengths slightly below the square-root scale, so that both the sum of conditional mean errors and the sum of third absolute moments tend to zero after normalization. Replacing the blocks in reverse order by independent normals proves the distributional bound. A dyadic maximal estimate gives the almost sure bound.

The argument uses the fixed integer digit base and independence of the digit sequence. The wider question about general self-similar measures without Fourier decay in [§1.4.2](https://arxiv.org/pdf/2610.28839v2#page=5) remains outside these conclusions.
