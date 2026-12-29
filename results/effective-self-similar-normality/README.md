# A rate of equidistribution for self-similar measures

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3491)

Sample a real number by repeatedly choosing between the two maps
```math
 x\mapsto 2x/3,\qquad x\mapsto 1-x/2
```
with fixed probabilities $`9/10`$ and $`1/10`$, independently at each step. Take the limit of the nested images of the unit interval. The images overlap, the second map reverses orientation, and the sampling is biased. How quickly do the fractional parts of $`2^n x`$ fill the circle? What if we also record $`4^n x`$ at the same time?

In this example almost every sample has a power rate. For some $`\delta>0`$ the fraction of the first $`N`$ pairs that land in any axis-parallel rectangle differs from its area by at most $`C(x)N^{-\delta}`$, simultaneously over all such rectangles. The initial intervals obtained by choosing the first map twice or the second map twice are disjoint, so the interval mass estimate below applies. The power condition uses the common primitive base two. Here $`a=\log_2(3/2)`$ is irrational, and for the nearest integer $`p`$ to $`qa`$ we have $`|3^q-2^{q+p}|\ge1`$, so $`\|qa\|\gg 3^{-q}`$ by the mean value theorem. This verifies the power condition below for both bases.

## General result

Take any non-atomic self-similar probability measure on the line, with a finite family of contracting similarities and strictly positive weights. Let $`m>1`$ be an integer. Assume at least one absolute contraction ratio has irrational logarithm in base $`m`$. Then for almost every sample the **interval discrepancy** of $`m^n x`$ modulo one satisfies
```math
 \sup_{0\le a\le b\le1}
 \left|\frac{\#\{1\le n\le N:\{m^n x\}\in[a,b)\}}{N}-(b-a)\right|
 \ll_x (\log\log N)^{-\sigma/8}.
```
Here $`\sigma>0`$ is any exponent for which the mass of an interval of length $`r`$ is at most $`C r^\sigma`$. Every such system has one.

This answers [Amir Algom's Problem 4.1](https://arxiv.org/pdf/2504.18192v1#page=13). The bound gives a rate for every continuous test function through its modulus of continuity. It holds even if all the logarithms have extraordinarily accurate simultaneous rational approximations. There is a power saving when the errors satisfy [condition (3)](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/effective-self-similar-normality/PROOF.md). The joint version allows any fixed finite list of distinct bases, each satisfying the hypothesis, and a separate smooth change of coordinates for each base.

## Reading the proof

1. The [theorem and deduction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/effective-self-similar-normality/PROOF.md) give the precise bounds and explain why a single rate independent of the modulus of continuity cannot work for all continuous functions.
2. The [conditional averages](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/effective-self-similar-normality/AVERAGES.md) let the number of steps between observing the code and observing the orbit grow with $`N`$. This leaves enough room to choose where to evaluate the Fourier transform.
3. The [random walk estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/effective-self-similar-normality/WALK.md) treats both well-distributed logarithms and small deviations from rational values. In the second case the delay magnifies those deviations until they give measurable cancellation.
4. The [lattice estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/effective-self-similar-normality/LATTICE.md) treats still smaller errors by temporarily replacing the contraction ratios with signed rational powers of an integer. It keeps track of the cost of that comparison as the denominator changes.
5. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/effective-self-similar-normality/SOURCES.md) describes sharper rates in special cases and the limits of the search for earlier solutions.

OpenAI Codex developed the arguments and wrote the proof. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/effective-self-similar-normality/REVIEW.md) identifies the versions checked and the scope of the independent AI readings. There is no external referee report.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) covers all numbered statements and the example. It proves the almost sure rate for incommensurable bases and gives power savings under the stronger arithmetic condition.
