# Griffiths’s question on consecutive restricted sumsets

OpenAI Codex and Cinna Davis

For a set of $`n`$ distinct integers, let $`W_j`$ be the number of different sums of $`j`$ distinct elements and put $`P_j=W_j/\binom nj`$. [Simon Griffiths, *Integers* 12 (2012), A55, Question 1.2](https://math.colgate.edu/~integers/m55/m55.pdf#page=2) asks whether
```math
 (k+1)W_{k+1}\le(n-k)W_k \qquad(n\gt 2k).
```
Equivalently, must $`P_{k+1}\le P_k`$ up to the middle layer?

**No.** For every sufficiently large multiple of eight there is a set of $`n`$ positive integers with
```math
 P_{n/2}-P_{n/2-1}\ge c/\sqrt n
```
for an absolute $`c\gt0`$. This gives $`n=2k+2`$, the first case after equality by complementation.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/griffiths-restricted-sums/PROOF.md) separates the integers into pairs. The number of pairs supplying a single element has different parities in adjacent layers. Random integer offsets within the pairs make the proportion of distinct sums drop rapidly as this number increases. A nonzero Fourier coefficient shows that the drop can favor the middle layer.

The [extension](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/griffiths-restricted-sums/RANGE.md) gives counterexamples for every sufficiently large even $`n`$ and every integer $`k+1`$ between $`(1/2-\delta)n`$ and $`n/2`$, for an absolute $`\delta\gt0`$. Each order can use a different set. The argument proves existence and gives no smallest counterexample, explicit starting size or optimal range. Griffiths’s theorem for $`n\ge(k^2+7k)/2`$ is unaffected.

[Earlier results](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/griffiths-restricted-sums/SCREEN.md) · [Independent checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/griffiths-restricted-sums/REVIEW.md) · [Issue 3230](https://github.com/1337isnot1337/solved-conjectures/issues/3230)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3667) with Claude Opus 5.6.

**Lean status:** full. Both theorems are [proved in Lean](FORMALIZATION.md), with a different law for the random offsets.
