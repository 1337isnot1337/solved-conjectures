# The exact rate of reciprocal polynomial approximation on the half-line

OpenAI Codex and Cinna Davis · 26 December 2026

How closely can $`1/P`$ approximate $`1/f`$ uniformly on $`[0,\infty)`$ when $`P`$ is a polynomial of degree at most $`n`$? In Problem 2, P. Erdős and A. R. Reddy asked whether the $`n`$th root of the least error tends to a number strictly between zero and one. They assumed that $`f`$ is entire with every Taylor coefficient strictly positive, order $`0\lt\rho\lt\infty`$ and equal positive finite lower type and type.

**Yes. The limit depends only on the order.** If $`u`$ is the median of the beta distribution with parameters $`\rho,1/2`$, then

```math
\lim_{n\to\infty}
\left(\inf_{\deg P\le n}\ \sup_{x\ge0}
\left|\frac1{f(x)}-\frac1{P(x)}\right|\right)^{1/n}
=\frac{1-\sqrt{1-u}}{1+\sqrt{1-u}}.
```

The denominators are ordinary real polynomials without zeros on the ray. Their coefficients are unrestricted. The proof allows $`f(z)=\sum_{k\ge0}a_kz^k`$ with $`a_0>0`$ and $`a_k\ge0`$ for $`k\ge1`$, provided $`\log f(r)\sim\tau r^\rho`$ for $`0\lt\tau\lt\infty`$.

For order one, $`u=3/4`$ gives the limit $`1/3`$. A. Schönhage obtained this value for $`f(z)=e^z`$ in 1973, <https://doi.org/10.1016/0021-9045(73)90042-7>. For order $`1/2`$ the median is $`1/2`$ by symmetry and the limit is $`3-2\sqrt2`$.

## Proof and sources

The proof chooses the interpolation nodes to compensate for the factor $`f^2`$ in the reciprocal error. With $`n+1`$ nodes we construct a denominator that stays positive on the whole ray. With $`n+2`$ nodes we obtain a lower bound for every denominator of degree at most $`n`$.

* Problem 2 appears on p. 33 of *Problems and results in rational approximation* (1976), <https://users.renyi.hu/~p_erdos/1976-37.pdf#page=7>, and p. 104 of *Rational Approximation* (1976), <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=27>.
* The proof gives the rate and both error bounds. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-reciprocal-approximation/PROOF.md>
* The review covers the original hypotheses, earlier results, checks of the proof and the two readings of Problem 10. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-reciprocal-approximation/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the mathematics in separate internal reviews. The proof has not been externally refereed. The literature review leaves some full texts unchecked, including S. M. Shah's 1979 paper.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3709) with Claude Opus 5.6.

**Lean status:** full. The theorem and the answer to Problem 2 are [proved in Lean](FORMALIZATION.md).

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The exact rate of reciprocal polynomial approximation on the half-line*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-reddy-reciprocal-approximation>. Please credit Erdős and Reddy for the question and Schönhage for the exponential case. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
