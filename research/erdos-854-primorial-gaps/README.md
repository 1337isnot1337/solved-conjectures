# Which gaps occur at a primorial?

[Research issue #1351](https://github.com/1337isnot1337/solved-conjectures/issues/1351) · [Erdős problem 854](https://www.erdosproblems.com/854) · [Source and status check](sources.md)

**Partial results, December 11, 2026.** The question comparing the number of lengths with the true maximum at every sufficiently large primorial is open in this work. The proofs below are research drafts, with no independent review or Lean verification.

Write $`P_k=\prod_{i=1}^k p_i`$, where $`p_i`$ is prime number $`i`$. Take consecutive differences of the increasing list of integers in $`[1,P_k)`$ coprime to $`P_k`$. Let $`D_k`$ be the set of these differences, $`M_k=\max D_k`$, and $`f_k`$ the first positive even integer missing from $`D_k`$. We work with $`k\ge3`$. Erdős asked for estimates for $`f_k`$ and whether $`|D_k|\gg M_k`$.

## Density-one theorem

For each fixed $`\delta>0`$, all but $`O_\delta(K/((\log K)^{1/8}\log\log K))`$ indices $`k\in[K,2K]`$ satisfy

```math
2|D_k|\ge (1-\delta)M_k.
```

In particular $`2|D_k|/M_k`$ tends to 1 in natural density. The exceptional set may depend on $`\delta`$. The [transfer to primorials](density.md) uses a [difference theorem for survivors of arbitrary residue classes](almost-all.md). Its proof uses a [Fourier estimate](fourier.md) for a signed minorant and [estimates at the boundary of the linear sieve](rosser.md).

## An initial interval at the known large-gap construction scale

For $`p=p_k`$ and absolute $`c>0`$, every even length from 2 through

```math
c p \log p\,\frac{\log_3 p}{\log_2 p}
```

occurs at $`P_k`$ for large $`k`$. Here $`\log_j`$ means iterated natural logarithm. In particular

```math
f_k\gg k(\log k)^2\,\frac{\log_3 k}{\log_2 k}.
```

The proof transfers the [unrestricted cover bound of Ford, Green, Konyagin, Maynard and Tao, (1.2)](https://arxiv.org/abs/1412.5029) to **every prescribed even length** in a constant fraction of that range. This does not give an upper bound for $`M_k`$.

## Comparing two levels

The [elementary transfer step](transfer.md) starts with an arbitrary covered interval of length $`N`$, which can be as long as $`M_j-1`$ at level $`j`$. The quantity $`r`$ counts the additional primes allowed. Each row gives a sufficient size of $`r`$, with rounding up and a sufficiently large constant $`C`$. Constants can depend on the fixed exponent.

| Conclusion at level $`j+r`$ | Sufficient $`r`$ |
| --- | --- |
| Every even length up to $`N/2`$ | $`C N^{1-a}/\log N`$ for fixed $`0\lt a\lt 1/\beta_2`$, with $`\beta_2`$ the dimension-two lower sifting limit |
| At least $`cN`$ distinct lengths | $`C N^{1-a}/\log N`$ for fixed $`0\lt a\lt 1/2`$ |
| At least $`cN(\log\log N)^2/((\log N)^2\log\log\log N)`$ distinct lengths | $`C\sqrt N/(\log N)^2`$ |
| All but $`o(N)`$ even lengths through $`N`$ | $`C\sqrt N/(\log N)^{1/8}`$ |

The third row uses [OpenAI, Theorem 1.2](https://github.com/openai/math/blob/main/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf). The first two use classical sieves. The [fourth row](density.md) gives the density-one theorem above. The third row has a smaller cost in primes and gives [a smaller exceptional set for a weaker comparison, and equality of growth exponents](consequences.md).

[Exact finite check](check.py) exercises assignment, deletion, repair, and passage back to internal gaps. It does not test the analytic estimates or their asymptotic thresholds.
