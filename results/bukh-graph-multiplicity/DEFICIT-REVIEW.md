# Review of the multiplicity deficit

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3319](https://github.com/1337isnot1337/solved-conjectures/issues/3319)

## Independent reading

An independent OpenAI Codex reader checked all four sections of the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/DEFICIT.md) at SHA-256 `164a257315b0ef12f87089495c6c7972816ec06ef2e9f253ae5d564e30ad853d`. The reader checked the concentration estimate and the single-bit comparison, the powers of the exceptional part, integrality of the limiting polynomial, strict interlacing, and the convex hull argument. The reader also checked the trace and Frobenius estimates, the loss under complementation, and the construction in degree two including trace $`-1`$.

The reader compared [Bukh, Theorem 7 and Sections 5.6 and 7](https://arxiv.org/pdf/1508.00145v5#page=7) and [Yatsyna, Theorem 2](https://arxiv.org/pdf/1808.01441v1#page=8) with the statements used here. The upper bound on the deficit uses the separately [reviewed construction](https://github.com/1337isnot1337/solved-conjectures/blob/645ded3b04f97e40016e0ed6d1199f6d3c9689e5/research/bukh-graph-multiplicity/REVIEW.md) as an input. This reading did not include an independent priority search. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/DEFICIT-SOURCES.md) records our searches and limitations.

## Checks by hand

* The probability estimate gives $`\Pr(h=0)\le\exp(-2(\mathbb E h)^2/n)`$. Only the mean of the Hamming distance is needed. The comparison with a flipped bit uses the same fixed center for the two points.
* For the constant moment the remainder is $`I-\sum_j P_j`$. Its rank is exactly $`n-dm`$. This moment forces the limiting polynomial to be monic even if some coordinates project entirely onto the exceptional space.
* For the degree-six example, set $`p(x)=x^3+x^2-2x-1`$. Multiplication gives $`p(x^3-3x)=(x^3+x^2-2x-1)(x^6-x^5-6x^4+6x^3+8x^2-8x+1)`$. The degree and absence of an interlacer are as in Yatsyna’s result.
* For $`T=-1`$ the bottom block of $`H`$ is $`-I`$. Adding $`C`$ removes its diagonal. Copies of this part of $`C`$ in the other blocks join distinct vertices and create no loops.

The written proof needs no computational search. The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-graph-multiplicity/FORMALIZATION.md) came after this reading.
