# Meylender–Thalmaier’s truncated-square conjecture

**Lean status:** partial. The strict four-shape covering inequality holds for every admissible truncation and convex body. Lean also checks the competing shapes. Identifying the covering scale with symplectic capacity remains a written step. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-297). [Earlier scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/meylender-thalmaier-truncated-square/FORMALIZATION.md).

**Strict inequality proved; proposed optimizer disproved.** Proves the strict systolic bound for every truncated-square product and disproves the proposed optimizer.

- [Disproof of the proposed optimizer](PROOF.md)
- [Proof of the strict systolic bound](STRICT-BOUND.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #459](https://github.com/1337isnot1337/solved-conjectures/issues/459)
- [Independent rational pentagon fixture](PENTAGON.md)
- [Exact rational pentagon checker](check_pentagon.py)

## Prove2Me submissions

Lean gives the parallelogram scale and a strict improvement for parameters near one. The independent covering proof is linked above. The identification with capacity remains a written step.

- [The actual cover has scale one and improves the proposed trapezoid](../../integrations/prove2me/missions/meylender-thalmaier-truncated-square/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_d6/hex_7c/Sol_Prove2MeMeylenderThalmaierTruncatedSquare_better_near_boundary.lean) · [@Nickrobbins95](https://prove2.me/submissions/dc569776-d903-400e-9ad0-abc4ff78720c) · 2026-12-09

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[Every convex body has ratio strictly below one in a genuine cut](../../integrations/prove2me/missions/meylender-thalmaier-truncated-square/strict-universal-bound.lean) · [Lean proof](../../integrations/mission-proofs/strict_universal_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For truncation legs $`0<a,b<1`$ and every compact convex planar body $`K`$ with nonempty interior, the square of the maximal four-shape covering scale of $`K`$ is strictly less than twice the product of the areas of $`K`$ and the truncated square. This is the strict bound in the covering formulation; identifying that scale with the Ekeland–Hofer–Zehnder capacity is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
