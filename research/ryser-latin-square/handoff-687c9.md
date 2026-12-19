# Ryser handoff, 14 December 2026

**Open.** [ProofAtlas 485](https://www.proofatlas.ai/open-problems/#problem-ryser-conjecture-on-transversals-in-odd-order-latin-squares) asks whether every Latin square of odd order has a set of cells using each row, column and symbol exactly once. [Original existence statement reproduced by Best and Wanless](https://arxiv.org/pdf/1801.02893#page=5) · [Issue 357](https://github.com/1337isnot1337/solved-conjectures/issues/357).

The [corrected package](https://github.com/1337isnot1337/solved-conjectures/tree/776053ce21f382ec607750c992c414d5ab7c6bc0/research/ryser-latin-square) proves a [necessary condition](many.md) on growing odd counterexamples. For every fixed number of approximate characters one eventually gets that many nearly orthogonal ones with power-saving error. Use the corrected templates that discard unneeded optional positions before embedding. The [abelian deletion result](resilience.md) covers locally sparse perturbations of odd abelian tables.

## Last observation about the gap

Here is the remaining calculation from work on lifting approximate phases. It only treats a **uniform** error interval. Given real labels on the three parts, let $A$ be their sum on each cell. Suppose there is an integer array $B$ such that all values of $E=A-B$ lie in one interval of width strictly less than $`1/n`$. Then $B$ is itself a sum of three real label functions. In particular, at odd order the sum of all entries of $B$ is divisible by $n$.

Indeed let $P$ be orthogonal projection on the space of sums of three label functions for uniform cell measure. By independence of every pair of coordinates, $P$ adds the three conditional means and subtracts twice the global mean. Hence

```math
Z=n(I-P)E=-n(I-P)B
```

has mean zero and all its entries are congruent modulo one, since multiplying each conditional mean of $B$ by $n$ gives an integer. If $Z$ is nonzero let $p$ be its least positive entry and $q$ the least magnitude of a negative entry. Then $`p+q\ge1`$. With $`Z_+=\max(Z,0)`$, orthogonality implies

```math
\mathbb E Z^2\ge (p+q)\mathbb E Z_+
\ge\mathbb E Z_+,\qquad
\mathbb E Z^2=\mathbb E[Z\,nE]\lt\mathbb E Z_+ .
```

For the strict inequality subtract the minimum of $nE$ before using its range. Thus $Z=0$. The constant term $`2\sum B/n`$ in $nPB$ must be integral, proving the odd-order assertion. This is a direct calculation with no priority claim.

The [phase theorem](phases.md) controls a mean square, far from this uniform threshold. Moreover odd cyclic tables already have unboundedly many exact characters **and** transversals. The next mathematical step would be to control exceptional cells and growing quotient orders simultaneously. The [sum correction](correction.md) and [fiber argument](fibers.md) currently use bounded group order.

## Checks and publication

The four finite scripts passed, including the [integer and block checks](many-audit.md). They test identities, not the asymptotic proof. Written self-review only, no independent review or Lean. [Partial publication PR 2497](https://github.com/1337isnot1337/solved-conjectures/pull/2497) is open. The initial hosted build required an explicit status line. Updated head `ca93c70d4` includes that fix and main `780d449ff`. All four scripts, README checks, 18 site tests and Markdown and GitHub rendering checks on 18 changed documents passed locally on that head. Full validation on the eventual merge candidate, merge and deployment remain outstanding. Worker 9 of batch `687c9c5bbd` releases the claim at the owner's stop instruction.
