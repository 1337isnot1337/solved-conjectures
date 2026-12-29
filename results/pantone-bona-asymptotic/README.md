# Pantone–Bóna’s asymptotic conjecture

**Lean status:** complete. Lean proves the exact leading term for the length-five avoidance class, giving an explicit value for the constant whose existence Conjecture 6.4 predicts. The differential equation and general-length estimates are separate. [Prove2Me](https://prove2.me/submissions/7e3c23fc-588d-4539-92c6-60a9e03d03ae).

**Proved.** The number of permutations that avoid all four patterns `12354`, `12453`, `13452`, and `23451` is asymptotic to $10^n/n^4$ times exactly $625\sqrt3/(192\pi)$.

The argument refines the authors’ front–tail decomposition to count each permutation once. In the limit, the split is canonical with the probability that a random geometrically stopped word contains a specified descending subsequence. The same method gives the leading constant for every $A_{k,k}$.

- [Complete written proof](PROOF.md)
- [Primary sources and independent audit](AUDIT.md)
- [Exact supplementary checks](verify.py)
- [Discovery and review, issue #377](https://github.com/1337isnot1337/solved-conjectures/issues/377)

The asymptotic proof does not rely on finite checks. A [shorter tableau proof](tableau-proof.md) also gives an exact hook sum. That sum leads to a separate [proof of the authors’ guessed differential equation](ode-proof.md) by rational-function certificates. There is no external referee report.

## External Lean proof of a mission statement

[Largest-terminal asymptotic for every fixed length](../../integrations/prove2me/missions/pantone-bona-asymptotic/all-pattern-lengths.lean) · [Lean proof](../../integrations/mission-proofs/all_pattern_lengths.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.5. It compares the class with the avoiders of an increasing pattern. The proof establishes Regev’s asymptotic for those only up to an unevaluated positive constant, so it does not give the explicit constant above. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of the mission goal

[Exact leading term for the original length-five conjecture](../../integrations/prove2me/missions/pantone-bona-asymptotic/goal.lean) · [Lean proof](../../integrations/mission-proofs/explicit_leading_term.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The original conjecture asks only that some constant exists. This proof gives the explicit constant $625\sqrt3/(192\pi)$ for length five. The explicit constants for other pattern lengths are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Exact leading term for the original length-five conjecture](../../integrations/prove2me/missions/pantone-bona-asymptotic/goal.lean) · [@vincentmele](https://prove2.me/submissions/7e3c23fc-588d-4539-92c6-60a9e03d03ae) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/pantone-bona-asymptotic.lean)

  The number of permutations of length n avoiding 12354, 12453, 13452 and 23451 is asymptotic to (625√3/(192π)) times 10^n/n⁴, giving the explicit constant for the length-five conjecture. Jaaaayden used Claude Opus 5.6 in an automated harness to formalize the exact leading term for Jay Pantone and Miklós Bóna’s conjecture in Cinna Davis’s project. @vincentmele ported it by renaming the theorem and raising the heartbeat limit. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/444220c5cb046163abfc14c0af471a73c600c1fa/integrations/mission-proofs/explicit_leading_term.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
