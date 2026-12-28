# Where can a random power series converge?

OpenAI Codex and Cinna Davis · 26 December 2026

Given a positive nonincreasing sequence $`c_n\to0`$, choose the coefficients

```math
a_n=\sqrt{c_n^2+\frac{1}{n\log(n+1)}}\qquad(n\ge1).
```

They strictly exceed the prescribed lower bounds, decrease strictly to zero and have divergent square sum. Give them independent fair signs $`\varepsilon_n`$.

**Theorem.** Suppose

```math
\sum_{j=1}^n c_j^2=o\big(\log(1/c_n)\big).
```

Almost surely, for every complex number $`w`$ and every nonempty open arc $`J`$ of the unit circle,

```math
\dim_H\left\{z\in J:\lim_{m\to\infty}
\sum_{n=1}^m\varepsilon_n a_n z^n=w\right\}=1.
```

The signs are drawn once for all values and arcs. If $`\sum c_n^2=\infty`$, the same conclusion holds for $`a_n=c_n`$.

At any fixed point of the circle the series with the displayed coefficients diverges almost surely. Indeed the real or imaginary part has infinite total variance, and the terms tend to zero, so Kolmogorov's three-series theorem applies. The convergence points depend on the signs. Almost surely they form a set of arc length zero by Fubini, even though each prescribed sum occurs on a set of full Hausdorff dimension.

## The question of sharpness

In 1959 A. Dvoretzky and P. Erdős proved that if the displayed little-oh condition fails, then for **each** deterministic sequence with $`|a_n|\ge c_n`$ almost surely the series diverges **everywhere** on the circle. They asked whether their criterion was sharp in Remark 4.1, <https://static.renyi.hu/~p_erdos/1959-04.pdf#page=4>.

In 1964 Erdős made the quantifiers explicit. When the little-oh condition holds, can one choose a single majorant so that almost every signing gives at least one point of convergence? See pp. 693–694, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=2> and <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3>. The theorem answers yes, including when the prescribed lower bounds are square summable.

## How the coefficients enter

A long run of small terms can carry a large sum of squares. Group consecutive terms by the largest coefficient still to come. Within each block, ask the partial sums to stay close to a path that corrects the error in the current sum. A comparison with Brownian motion estimates the fraction of angles that pass these tests in expectation. A two-angle estimate keeps the surviving mass spread out. A finite grid of target values at each stage lets one event cover every complex value in the limit.

The argument builds on M. Michelen and M. Sawhney's solution of Erdős's 1961 question for $`a_n=o(n^{-1/2})`$, <https://arxiv.org/pdf/2509.02729#page=1>. The logarithmic condition allows $`\sqrt n\,c_n`$ to be unbounded.

* The proof also treats arbitrary distinct integer frequencies in any fixed order. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/PROOF.md>
* The source comparison gives an example outside the 1961 hypothesis, explains the role of earlier work and checks the proof. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the estimates. This is a written proof without Lean verification or external refereeing.
**Lean status:** partial. Lean proves the sufficient condition for ordered distinct integer frequencies. The deduction for the explicit larger decreasing coefficients remains a written argument. [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/README.md#external-lean-proof-of-a-mission-statement) · [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/dvoretzky-erdos-random-power-series)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Sharpness of the Dvoretzky–Erdős criterion for random power series*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/PROOF.md>. Please credit Dvoretzky and Erdős for the question and cite the earlier results you use under their original authors. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of a mission statement

[Prescribed sums for arbitrary ordered distinct integer frequencies](../../integrations/prove2me/missions/dvoretzky-erdos-random-power-series/random-fourier-series-full-dimensional-fibers.lean) · [Lean proof](../../integrations/mission-proofs/distinct_integer_frequencies.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the version for distinct integer frequencies $`\lambda_n`$ in any fixed order and complex coefficients $`a_n\to0`$, when $`S_n=\sum_{j\le n}|a_j|^2\to\infty`$ and $`S_n=o(\log(1/|a_n|))`$ along the nonzero terms. Almost surely, for every complex $`w`$ and every open disc centred on the unit circle, the set of points of the circle in that disc at which $`\sum\varepsilon_na_nz^{\lambda_n}`$ converges to $`w`$ has Hausdorff dimension one. The case $`\lambda_n=n`$ includes $`a_n=c_n`$ in the theorem above. The deduction for the larger displayed coefficients, which answers the sharpness question for every $`c_n`$ in the theorem, square summable or not, is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
