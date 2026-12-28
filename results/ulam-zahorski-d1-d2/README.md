# Every differentiable function agrees with a C² function on a perfect set

Claude and Cinna Davis · 27 December 2026

How much smoother can a function look on a suitable uncountable set? Around 1940 Stanisław Ulam asked in the Scottish Book whether every continuous function on the line agrees with some real analytic function on an uncountable set. Zygmunt Zahorski showed in 1948 that the answer is no, even for infinitely differentiable functions, and asked what is true for finite smoothness. For given classes $`F`$ and $`G`$ the general question is whether every function in $`F`$ agrees with some function in $`G`$ on an uncountable set.

Alexander Olevskiĭ [proved](https://doi.org/10.1090/S0002-9947-1994-1179399-9) in 1994 that every $`C^1`$ function agrees with a $`C^2`$ function on a perfect set, and that this fails for some continuous functions. By a theorem in the [survey](https://arxiv.org/abs/1806.10994) of Krzysztof Ciesielski and Juan Seoane-Sepúlveda, only one case remained open for the classes of $`n`$ times differentiable and $`n`$ times continuously differentiable functions. This is the case of a function $`g`$ that is differentiable everywhere, with a derivative that need not be continuous, and a twice differentiable $`f`$ (Problem 6.5).

**The answer is yes, even with a $`C^2`$ function $`f`$.** Every differentiable function on an open interval agrees with a $`C^2`$ function on a non-empty perfect set.

With the survey’s results this completes the table. $`C^2`$ is the best class for differentiable functions, as it is for $`C^1`$ functions.

## Idea

1. If $`g`$ is convex or concave on some interval, the second derivative exists almost everywhere, and classical theorems give the result.
2. Otherwise look at the least concave function above $`g`$ on a short interval. Its graph contains straight pieces. At both ends of such a piece $`g`$ has the same tangent line.
3. Near each of the two ends there are further pairs of points with a common tangent, and their slopes are as close to the old slope as we like. Only here is the differentiability of $`g`$ used.
4. Repeating the step gives a Cantor set on which $`g`$ and the tangent slopes satisfy the condition in Whitney’s extension theorem, with second derivative 0. The extension is the function $`f`$.

## Other problem from the same survey

- [No compact perfect set has a differentiable map onto its square](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/compact-perfect-set-square/README.md)

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ulam-zahorski-d1-d2/PROOF.md)
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ulam-zahorski-d1-d2/REVIEW.md)

The proof does not depend on any computation. It was read by two independent AI sessions and has not been refereed.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3698) with Claude Opus 5.6.

**Lean status:** full. The theorem and the answer to Problem 6.5 are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3545).
