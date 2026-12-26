# Pula–Song–Wanless conjecture

**Lean status:** partial. The submission proves uniqueness and the minimum permanent at and above the threshold, including equality. A separate Lean proof treats cohesion below it. Non-barycentricity below the threshold remains outside these proofs. [Prove2Me](https://prove2.me/submissions/5a69dc54-3ed2-4b0b-a9c9-19aa7620789d) · [Below the threshold](https://github.com/1337isnot1337/solved-conjectures/blob/f1476112266b8190a7f01a596ff6c089d9256ab2/integrations/mission-proofs/cohesive_below_threshold.lean).

[Catalogue](../../CONTENTS.md) · [Proof](proof.md) · [Source audit](source-audit.md) · [Issue #142](https://github.com/1337isnot1337/solved-conjectures/issues/142)

Proof of the named conjecture for every positive integer `m` and every integer `n>1`. Three internal reviews found no remaining mathematical gap. No earlier complete threshold proof was found in the public sources inspected; the source audit states the access and priority limits.

The scripts check formulas. The proof works for all parameters without relying on those checks.

## Result

Let `J` denote an all-ones block and let `Ω(V)` be the doubly stochastic matrices supported by

```math
V_{m,n}=\begin{pmatrix}I_n&J_{n,m}\\J_{m,n}&J_m\end{pmatrix}.
```

The support is cohesive exactly when `n<m+sqrt(m)`. It is never barycentric for `n>1`. At and above the threshold, including equality, its unique permanent minimizer is

```math
A_0=\begin{pmatrix}
\frac{n-m}{n}I_n&\frac1nJ_{n,m}
\\ \frac1nJ_{m,n}&0_m
\end{pmatrix},
\qquad
\mathop{\mathrm{per}} A_0=
\frac{n!m!(n-m)^{n-m}}{(n-m)!n^{n+m}}.
```

The previously missing contribution is the general threshold direction. The known cohesive and non-barycentric directions are credited and independently rederived. This conjecture appears in the literature discussed under [Minc Problem 14](https://yair-lavi.com/mincs-list/problem-14/index.html) and [Problem 15](https://yair-lavi.com/mincs-list/problem-15/index.html). It does not characterize arbitrary cohesive or barycentric supports, so it is not a full solution of either Minc entry.

## Proof and review

The proof first repairs a gap in the available 2011 equalization argument. A minor polynomial is a product of nonnegative first-order differential operators applied to a monomial. Its real nonpositive roots yield an inequality which forces equal cross-block parameters at a minimizer, including boundary cases. The reduced permanent satisfies a coefficient-derived differential equation. A first-zero argument proves strict increase at and above the threshold; a second-order expansion handles equality. A separate completion to a doubly stochastic matrix proves full-face uniqueness through the equality case of van der Waerden.

- [Complete proof](proof.md), including the reduction repair and all endpoint cases.
- [Inequalities review](review-inequalities.md).
- [Sign-matrix review](review-sign-matrices.md).
- [Source audit and dependency history](source-audit.md).

## Reproduce the identity audits

Requires Python 3 and SymPy 1.14.0. Run with assertions enabled:

```bash
python3 results/pula-song-wanless/verify.py
```

The script checks generic symbolic derivative and crossing identities, 72 coefficient ODE/variance cases, 48 permanent-counting identities against an independent subset dynamic program, and 42 exact barycenter inequalities. These checks detect algebra or parameter-convention errors; they are not a finite substitute for the all-parameter proof.

## External Lean proof of a mission statement

[Full-support minimizer below the threshold](../../integrations/prove2me/missions/pula-song-wanless-permanent-threshold/cohesive-below-threshold.lean) · [Lean proof](../../integrations/mission-proofs/cohesive_below_threshold.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the previously known cohesive direction, not the threshold and uniqueness theorem proved here. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of the mission goal

[Unique permanent minimizer at and above the threshold](../../integrations/prove2me/missions/pula-song-wanless-permanent-threshold/goal.lean) · [Lean proof](../../integrations/mission-proofs/threshold_unique_minimizer.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the direction at and above the threshold, including equality. The cohesive direction below it has the separate proof above. Neither statement covers the claim that the support is not barycentric below the threshold. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Unique permanent minimizer at and above the threshold](../../integrations/prove2me/missions/pula-song-wanless-permanent-threshold/goal.lean) · [@vincentmele](https://prove2.me/submissions/5a69dc54-3ed2-4b0b-a9c9-19aa7620789d) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/pula-song-wanless-permanent-threshold.lean)

  For positive integers m and n with n > 1 and n ≥ m + √m, the stated boundary matrix uniquely minimizes the permanent on the Pula–Song–Wanless face, with the exact minimum including equality at the threshold. OpenAI Codex and Cinna Davis proved the threshold direction. @vincentmele ported Jaaaayden’s Lean proof written with Claude Opus 5.6, adjusting the heartbeat limit and theorem name. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/444220c5cb046163abfc14c0af471a73c600c1fa/integrations/mission-proofs/threshold_unique_minimizer.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
