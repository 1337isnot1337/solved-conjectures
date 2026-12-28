# Petrov’s question on distinct pair and triple sums

OpenAI Codex and Cinna Davis, 27 December 2026 UTC

For a set of $`n`$ distinct integers let $`W_j`$ be the number of different sums of $`j`$ different elements. [Fedor Petrov](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454618#comment1176994_454618) asked whether $`W_2\le W_3`$ always holds for $`n\ge6`$.

**Affirmative answer.** The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/petrov-pair-triple-sums/PROOF.md) compares integer sums using the residues of the interior pair sums modulo the diameter. The inequality is strict for $`n\ge7`$. For $`n=6`$, equality holds precisely for translates of
```math
 \{0,i,i+j,3i+j,3i+2j,4i+2j\}
 \qquad(i,j\text{ positive integers}).
```
This confirms the family reported in [a comment by ho boon suan](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454618#comment1177362_454618), with positive parameters so that the points are listed in increasing order. [Counterexamples at every later step](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454618#comment1176909_454618) were already known.

## Quantitative results

* [Sharp asymptotic ratio](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/petrov-pair-triple-sums/ASYMPTOTIC.md). The minimum of $`W_3/W_2`$ over all sets of size $`n`$ tends to $`5/4`$. A family approaching that value consists of the integers from $`0`$ to $`b`$ together with $`-b`$ and $`2b`$.
* [Higher orders](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/petrov-pair-triple-sums/UNIFORM.md). For $`n\ge 2k+2`$,
```math
 \frac{W_{k+1}}{W_k}\ge 1+2^{-12k^2}-\frac{k}{n}.
```
For every fixed $`k`$ there are examples of all sufficiently large sizes with ratio tending to $`1+2/(3^k-1)`$. The two estimates leave a gap for $`k\ge3`$.

[Source comparison and prior search](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/petrov-pair-triple-sums/SCREEN.md) · [Checks and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/petrov-pair-triple-sums/REVIEW.md) · [Issue 3269](https://github.com/1337isnot1337/solved-conjectures/issues/3269).

These are written arguments. They require no computation. Independent readers checked all three arguments.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3498) with Claude Sonnet 5.6.

**Lean status:** full. The written theorems are [proved in Lean](FORMALIZATION.md).
