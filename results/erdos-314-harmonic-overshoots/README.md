# The optimal power in the Erdős–Graham harmonic overshoot problem

OpenAI Codex and Cinna Davis, 27 December 2026

Start at a positive integer $`n`$ and add
$`1/n,1/(n+1),\ldots`$ until the sum first reaches or exceeds one.
Write $`\epsilon_n`$ for the excess. We prove that
$`n^{2+\delta}\epsilon_n\to+\infty`$ for every fixed $`\delta>0`$.
This is the second assertion on
[printed page 41 of Erdős and Graham](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=37).

A sum below one can be closer than the first overshoot.
For example, starting at $`3`$ gives $`19/20`$ through $`6`$ and $`153/140`$
through $`7`$. The two errors are $`1/20`$ and $`13/140`$, respectively.
Our estimate covers both choices. For every $`\eta>0`$,

```math
 n^2\left(\frac{\log n}{\log\log n}\right)^{2+\eta}
 \min_{m\ge n}\left|\sum_{k=n}^m\frac1k-1\right|
 \longrightarrow+\infty .
```

Thus even a sum just below one cannot improve the exponent two.
[Lim and Steinerberger](https://doi.org/10.1112/mtk.70009) proved
$`\liminf n^2\epsilon_n=0`$, which is why
[Erdős problem 314](https://www.erdosproblems.com/314) is marked solved.
Together the two results determine the power of $`n`$. The best logarithmic
factor is still undetermined.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3681) with Claude Opus 5.6.

**Lean status:** full. The power bound, the logarithmic bound and the subspace estimate are [proved in Lean](FORMALIZATION.md).

## How the proof works

Let $`q=2n-1`$, $`p=2m+1`$, and $`w=(e-e^{-1})/6`$.
A power improvement would make $`q(p-eq)`$ approach $`w`$ with a power saving.
The obstruction is a single choice of four integer coordinates,
$`(q^2,pq,p^2,1)`$. Two linear forms on them are then small. One measures
the error in the approximation to $`w`$, and the other is exactly
$`(p-eq)^2`$. This square is small enough to balance the largest coordinate.

[The harmonic-sum proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-314-harmonic-overshoots/REDUCTION.md)
uses this argument directly for the question in the book. For the
logarithmic bound, the two tails of Euler's continued fraction for $`e`$
give a new approximation on a much smaller scale. The same four forms,
now with $`w`$ in place of $`e`$, rule it out.

[The verification of Barez’s subspace estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-314-harmonic-overshoots/EXPONENTIAL.md)
explains why smallness imposes a fixed rational relation even though
the coefficients belong to $`\mathbb Q(e)`$. The needed estimate is
[Lemma 6 of Sayed Barez](https://hexagonmath.org/pdf/2612.05926v1#page=7).
The key is to count independent
Taylor conditions beginning with those that require the highest orders of
vanishing. This count also bounds the multiplicity of the Wronskian,
so enough independent derivatives survive at the point of evaluation.

[Source comparison and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-314-harmonic-overshoots/AUDIT.md)
cover both parts of the proof. The
[tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1837)
contains the earlier outline and the publication record.
