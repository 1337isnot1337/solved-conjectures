# Erdős’s good coprime sieve sequence problem

> **Unused draft, archived 26 December 2026.** The independent review was unfinished. The statements about publication and verification in this draft were prospective. See the [external resolutions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1101-good-sieve-sequences/README.md).

**Lean status:** none.

**Partial theorem.** For every function $`\psi(n)\to\infty`$ there is a good sequence of primes with $`u_n\le n^{\psi(n)}`$ for all large $`n`$. So any growth faster than polynomial admits a good sequence. Quasi-polynomial growth such as $`u_n\le n^{\log\log n}`$ is enough. For every $`C>90`$ there is also a sequence of primes with $`n^C\le u_n<4(n+1)^C`$ and
```math
\limsup_{x\to\infty}\frac{\max_{a_k\lt x}(a_{k+1}-a_k)}{t_x\prod_i(1-1/u_i)^{-1}}\le 1+\frac{90}{C}.
```
Here $`a_1<a_2<\cdots`$ are the integers divisible by no $`u_i`$, and $`t_x`$ is the number of initial terms whose product is at most $`x`$.

[Erdős Problem 1101](https://www.erdosproblems.com/1101) asks two questions. Is there a good sequence with $`u_n<n^{O(1)}`$? Is there one with $`u_n\le e^{o(n)}`$? Peter Li answered the second question on the [problem's forum thread](https://www.erdosproblems.com/forum/thread/1101) on 27 April 2026, with a random prime sequence satisfying $`\log u_n=\sqrt n+O(n^{-1/2})`$. The theorems here push his certificate method down to the polynomial threshold of the first question. The first question remains open in both directions, so this is not counted as a solved conjecture.

- [Written proof](PROOF.md)
- [Independent review and sources](REVIEW.md)
- [Numerical check of the certificate bound](cert_bound.py)

Independent AI written-proof review; no Lean formalization or external refereeing.

If you use these results, please credit the problem author, Peter Li's certificate method, and Cinna Davis’s proof, and cite [the project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1101-good-sequences/PROOF.md).
