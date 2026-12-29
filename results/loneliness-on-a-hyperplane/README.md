# Random lonely runners with one prescribed speed relation

Beck and Everett ask how the maximum loneliness of random runners changes when their speeds satisfy a fixed linear relation. We condition their uniform box model on that relation. [Original question, §4](https://arxiv.org/html/2609.06259v2#S4)

For example, consider positive distinct speeds $a,b,a+b$. Their maximum loneliness converges in probability to $1/3$, and the limiting probability of attaining $1/3$ exactly is $1/4$.

For any admissible primitive relation $m\cdot v=0$ and starting positions $s$, the general limit is

```math
\frac12-\frac{\|m\cdot((1/2,\ldots,1/2)-s)\|_{\mathbb R/\mathbb Z}}{\|m\|_1}.
```

For each fixed tolerance, the exceptional fraction is $O(1/N)$ for speeds up to $N$, uniformly over starting positions. The proof also gives the limiting law for random starting positions and counts exact attainment in the unshifted full-support case. This answers the statistical question under the stated sampling model. [Proof](PROOF.md) · [Exact checks](verify.py)

## Lean formalization

All statements of the note are formally verified: the deterministic bound,
uniform probability estimate, fixed and independent-shift laws, exact
quasipolynomial counts and degree bound, endpoint formula, and rate sharpness.
The original sampling model and mathematical hypotheses are preserved.

The exact 72-module closure passed fresh strict source checks, an audit of
all 1,403 owned declarations including private declarations, and 72 stock
kernel replays. All 106 required endpoints have theorem kind. See the
[checked statements and immutable evidence](LEAN.md).

## Prove2Me verification on 28 December 2026

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/loneliness-on-a-hyperplane/goal.lean) · [@vincentmele](https://prove2.me/submissions/8972fc87-08c6-4d44-b12c-4cdf344602d5) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/loneliness-on-a-hyperplane.lean) · [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#hyperplane)

For each admissible primitive normal the bound holds for every sampled speed and shift. For fixed positive tolerance, the failure fraction is $`O(1/N)`$ and the sample is eventually nonempty. The submission ports the [original Lean argument](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b/results/loneliness-on-a-hyperplane).
