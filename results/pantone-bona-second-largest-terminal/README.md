# Pantone–Bóna’s second-largest-terminal asymptotic conjecture

**Proved.** The number of permutations avoiding all four patterns `12345`, `12453`, `13452`, and `23451` is asymptotic to $9^n/n^3$ times exactly $27\sqrt3/(32\pi)$.

This resolves Conjecture 6.3 for $A_{5,4}$, not the neighboring equal-index $A_{5,5}$ conjecture. The method counts a decreasing tail whose labels occupy a single gap between rank markers. A uniform survival estimate for tableau walks controls long gaps and makes the exact asymptotic possible. The proof also gives the full leading term across the second-largest-terminal family.

- [Complete written proof](PROOF.md)
- [Lean statements and verification receipt](FORMALIZATION.md)
- [Primary sources and independent audit](AUDIT.md)
- [Exact supplementary checker](verify.py)
- [Discovery and review, issue #380](https://github.com/1337isnot1337/solved-conjectures/issues/380)

**Lean status:** complete. The [Lean corollary](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/Prove2MeSecondLargestTerminalAvoidance_explicit_leading_term.lean) proves Conjecture 6.3 with the leading constant $`27\sqrt{3}/(32\pi)`$. It uses the general comparison and a length-four avoidance estimate from [PR 3077](https://github.com/1337isnot1337/solved-conjectures/pull/3077). The separate [tableau decomposition](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pantone-bona-second-largest-terminal/FORMALIZATION.md) in the shared Lean package still uses explicit hypotheses for its final limit.

No guessed differential equation, external referee review, or exclusive priority is claimed.

## External Lean proofs

For the [mission statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/pantone-bona-second-largest-terminal/goal.lean), the [Lean corollary](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/Prove2MeSecondLargestTerminalAvoidance_explicit_leading_term.lean) multiplies the two limits. A positive limiting ratio ensures that the increasing-pattern count is eventually nonzero, so cancellation is valid.

[Second-largest-terminal asymptotic for all fixed lengths](../../integrations/prove2me/missions/pantone-bona-second-largest-terminal/all-pattern-lengths.lean) · [Lean proof](../../integrations/mission-proofs/Prove2MeSecondLargestTerminalAvoidance_all_pattern_lengths.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every fixed $`d\ge2`$, take the patterns of length $`d+2`$ whose first $`d+1`$ entries increase and whose last entry is not their second largest. The number of permutations of length $`n`$ avoiding all of them is asymptotic to $`n/(d(d-1))`$ times the number avoiding $`12\cdots(d+1)`$. The case $`d=3`$ is the class above. Regev’s theorem, which turns this into formula (1) of the [written proof](PROOF.md), is not part of the statement. On its own the statement gives neither the constant $`27\sqrt3/(32\pi)`$ nor the scale $`9^n n^{-3}`$. The [largest-terminal proofs](../pantone-bona-asymptotic/README.md) concern a different family. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me verification on 28 December 2026

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/pantone-bona-second-largest-terminal/goal.lean) · [@garyholm](https://prove2.me/submissions/dacaa50c-477b-4d9d-a3f7-145761c50ee3) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/pantone-bona-second-largest-terminal.lean) · [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#second-largest)

The number of permutations avoiding 12345, 12453, 13452 and 23451 is asymptotic to $`(27\sqrt{3}/(32\pi))9^n/n^3`$. The submission adapts the project’s corollary and Jaaaayden’s proof of the third-largest case. It uses the comparison for all pattern lengths.
