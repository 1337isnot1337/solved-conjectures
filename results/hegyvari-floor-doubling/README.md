# Hegyvári’s conjecture

**Lean status:** complete. The rational-ratio proof gives strong completeness after every finite deletion when the ratio is not a power of two and at least one parameter is nondyadic. The shared proof gives both obstructions. Yingzhe Yu and Kani Chen proved the irrational case earlier. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-95).

**All admissible ratios.** [@Nickrobbins95](https://prove2.me/submissions/808f4326-89eb-43a4-a3ba-c586fcf360a5) supplied a [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/hegyvari-floor-doubling.lean) of the [full positive direction](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/hegyvari-floor-doubling/goal.lean), accepted by Prove2Me on 26 December 2026. It allows irrational as well as rational ratios. The proof starts both rays beyond the largest deleted value and uses disjoint tails to obtain a sum of distinct positive integers. Jaaaayden’s [rational-ratio proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/rational_ratio.lean), written with Claude Opus 5.6, gives another proof in that case.

**Related earlier work.** The irrational-ratio case taken as input below was proved earlier, with a Lean formalization, by Yingzhe Yu and Kani Chen in [Andrewyzzz/erdos354](https://github.com/Andrewyzzz/erdos354), a repository created on 12 September 2026, before Kohlmeyer and Kruer's paper. Wouter van Doorn's comments on the [erdosproblems.com forum](https://www.erdosproblems.com/forum/thread/354) prove plain completeness, not strong completeness, when $`\min(\alpha,\beta)<2`$ and $`\max(\alpha,\beta)<3`$, which includes some rational ratios. Strong completeness for the rational ratios treated here is in neither source.

**Shared Lean package.** Both obstructions to strong completeness are proved for the actual values. For an admissible pair of positive parameters the distinct-value assertion after finite deletions is equivalent to indexed completeness on every common tail. The positive indexed theorem remains a hypothesis. [Lean source](../../lean/Conjectures/HegyvariFloorDoublingEquivalence.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#hegyvarifloordoublingequivalence)

**Proved.** Proves strong completeness of the two-ray set across the remaining rational ratios that are not powers of two, with exact strong-completeness obstructions.

- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #446](https://github.com/1337isnot1337/solved-conjectures/issues/446)

## External Lean proof of a mission statement

[Strong completeness on every eligible rational-ratio line](../../integrations/prove2me/missions/hegyvari-floor-doubling/rational-ratio.lean) · [Lean proof](../../integrations/mission-proofs/rational_ratio.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the rational-ratio case: for positive $`\alpha,\beta`$ whose ratio is rational and not an integer power of two, and which are not both dyadic, the two-ray set is strongly complete. Irrational ratios are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
