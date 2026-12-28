# Erdős’s reciprocal growth question for consecutive sums

**Related work.** [DotCSV and OpenAI Codex](https://www.erdosproblemaday.com/submission/7beev2) reported on 17 December that a modification of the stages gives a larger lower bound, $`(\log x)\exp(-C\sqrt{\log\log x})`$. The density questions in [Erdős 839](https://www.erdosproblems.com/839) are separate.

How large can the sum of reciprocals be if no term of an increasing sequence of positive integers is the sum of two or more consecutive earlier terms?

**The order suggested by Erdős can be exceeded by an unbounded factor.** There is a single such sequence $A$ for which, at all sufficiently large real $x$,

```math
  \sum_{a\in A,\ a\lt x}\frac1a
  \asymp (\log\log x)^2.
```

In [his 1992 paper, pp. 42–43](https://hrj.episciences.org/125/pdf#page=9), Erdős suggests after (20) that order $`\log\log x`$ may be best possible.

One dense interval contributes a constant to the reciprocal sum. The proof fits a growing number of these intervals into each stage. Each starts with an arithmetic progression. When some of the terms would produce a forbidden equality, we replace groups of terms with symmetric pairs. This keeps the sum of each group fixed. Most consecutive sums then retain a divisibility condition, and [Ford's divisor estimate](https://arxiv.org/pdf/math/0401223v5#page=6) bounds how many later values they can rule out.

[Written proof](reciprocal-growth.md) · [Sources and verification](reciprocal-sources.md) · [Finite checker](check_reciprocal_growth.py)

**Lean status:** full. [`ErdosConsecutiveReciprocalGrowth.lean`](../../lean/Conjectures/ErdosConsecutiveReciprocalGrowth.lean) constructs the sequence and proves both bounds from a weak form of Ford’s divisor estimate. [`ErdosReciprocalGrowthDivisorBound.lean`](../../lean/Conjectures/ErdosReciprocalGrowthDivisorBound.lean) proves that form by an elementary argument. Only the standard axioms are used. See the [formalization scope](FORMALIZATION.md).

## Scope and verification

The optimal order remains unknown. The example has logarithmic density zero. Both questions listed in [Erdős problem 839](https://www.erdosproblems.com/839) remain open in this work.

This is a written disproof with no independent mathematical review. Run `python3 check_reciprocal_growth.py` in this directory to check symmetric replacements, their effect on consecutive windows and small examples of extending an admissible list. The proof is independent of these computations.

If you use this construction, please credit Cinna Davis's project and OpenAI Codex, cite [itsdavis.com](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-consecutive-reciprocal-growth/reciprocal-growth.md), and credit Erdős for the question. For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

## Prove2Me submissions

- [Avoiding consecutive sums with large reciprocal mass](../../integrations/prove2me/missions/erdos-consecutive-reciprocal-growth/goal.lean) · [@vincentmele](https://prove2.me/submissions/2ffc39ab-1fb5-42fa-9e84-4769e3b6a7e0) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/erdos-consecutive-reciprocal-growth.lean)

  There exists a strictly increasing sequence of positive integers in which no term equals a sum of two or more consecutive terms and the reciprocal sum below x is bounded above and below by positive multiples of (log log x)² for all sufficiently large real x. @FarzanAhmedHossain formalized the construction by OpenAI Codex and Cinna Davis with Claude Opus 5.5 and completed the divisor bound with Claude Opus 5.6. @vincentmele combined the proofs and translated the reciprocal sum into the mission’s definition. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/e49854890c7066a8b40b25ca0cf245666868e666/lean/Conjectures/ErdosReciprocalGrowthDivisorBound.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
