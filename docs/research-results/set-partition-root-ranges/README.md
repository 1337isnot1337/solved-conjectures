# Ordinary set partitions by large blocks

- [Cubic and large-cutoff real-rootedness](CUBIC_REPORT.md)
- [Quadratic real-rootedness](QUADRATIC_REPORT.md)
- [Consecutive interlacing](INTERLACING_REPORT.md)

## Review and attribution

Farzeen Ilyas Zargar (@farilyaz) contributed this argument with AI assistance. The [research PR and maintainer review](https://github.com/1337isnot1337/solved-conjectures/pull/3016#issuecomment-8106942385) record the independent mathematical checks and reproduced computations. The [contributed files](https://github.com/1337isnot1337/solved-conjectures/pull/3016/files) identify the MathProofs source and MIT license.

[Chengyi Fang](https://hexagonmath.org/pdf/2611.01129v4#page=2) gives a counterexample at $`j=9`$, $`n=18420`$. His [Theorem 4](https://hexagonmath.org/pdf/2611.01129v4#page=9) classifies the cutoffs that give only real roots in every row, and the paper treats eventual interlacing for fixed cutoffs. Fang’s [Lean certificate](https://github.com/F1Justin/MathLab/releases/tag/row18420-kernel-v1.0.0) and [the port by @galgantar](https://github.com/lefttosolve2/open-math-agents/pull/293821) concern that counterexample.

Zargar proves bounds for specified rows as the cutoff varies. For example, when $`n+1\le4j`$, the interlacing proof uses the reviewed root interval lemma for $`j\ge131072`$. A separate exact computation checks $`4\le j\le100`$ in the same range of rows.
