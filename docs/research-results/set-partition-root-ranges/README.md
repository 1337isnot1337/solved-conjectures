# Ordinary set partitions by large blocks

- [Cubic and large-cutoff real-rootedness](CUBIC_REPORT.md)
- [Quadratic real-rootedness](QUADRATIC_REPORT.md)
- [Consecutive interlacing](INTERLACING_REPORT.md)

## Review and attribution

Farzeen Ilyas Zargar (@farilyaz) contributed this argument with AI assistance. The [research PR and maintainer review](https://github.com/1337isnot1337/solved-conjectures/pull/3016#issuecomment-8106942385) record the independent mathematical checks and reproduced computations. The [contributed files](https://github.com/1337isnot1337/solved-conjectures/pull/3016/files) identify the MathProofs source and MIT license.

[Chengyi Fang](https://hexagonmath.org/pdf/2611.01129v4#page=2) gives a counterexample at $`j=9`$, $`n=18420`$. His [Theorem 4](https://hexagonmath.org/pdf/2611.01129v4#page=9) classifies the cutoffs that give only real roots in every row, and the paper treats eventual interlacing for fixed cutoffs. Fang’s [Lean certificate](https://github.com/F1Justin/MathLab/releases/tag/row18420-kernel-v1.0.0) and [the port by @galgantar](https://github.com/lefttosolve2/open-math-agents/pull/293821) concern that counterexample.

[Hualei Li’s 29 November preprint, Theorem 1](https://zenodo.org/records/24649962/files/big-blocks-j4.pdf#page=1) reports a computer-assisted proof for every row at $`j=4`$. For a fixed cutoff the all-row result now extends through $`j=8`$ by Fang’s Theorem 4. The root checks in Lean for the counterexample have a narrower scope.

**Growing cutoffs.** [Chengyi Fang’s 9 December paper, Theorem 1](https://hexagonmath.org/pdf/2612.00873v1#page=1) gives simple negative zeros for every integer $`n^\alpha\le j\le n`$ once $`n`$ is sufficiently large for a fixed $`\alpha>0`$. This includes the asymptotic range of the analytic theorem in the 26 November draft. [Theorem 6](https://hexagonmath.org/pdf/2612.00873v1#page=7) puts the largest cutoff admitting a nonreal zero at $`(1/2+o(1))W(n)^{3/2}`$, where $`W(n)e^{W(n)}=n`$. The explicit finite thresholds here require a separate comparison.

**Interlacing comparison.** [Fang’s Theorem 8](https://hexagonmath.org/pdf/2612.00873v1#page=14) gives strict interlacing between any two positive-degree rows in $`[N-j,N]`$ at sufficiently large $`N`$ in its growing-cutoff range. In particular it covers the consecutive pairs with $`N\le4j`$ for sufficiently large $`N`$. The calculation and explicit cutoffs in the project concern specified finite ranges as well.

Zargar proves bounds for specified rows as the cutoff varies. For example, when $`n+1\le4j`$, the interlacing proof uses the reviewed root interval lemma for $`j\ge131072`$. A separate exact computation checks $`4\le j\le100`$ in the same range of rows.
