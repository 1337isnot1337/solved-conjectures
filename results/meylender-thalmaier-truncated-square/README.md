# Meylender–Thalmaier’s truncated-square conjecture

**Strict inequality proved; proposed optimizer disproved.** Proves the strict systolic bound for every truncated-square product and disproves the proposed optimizer.

**Lean status:** partial. Lean proves the exact Lebesgue areas and maximal four-shape covering scales of the parallelogram and rational pentagon, and the strict comparisons with the source’s trapezoid formula. The first comparison also holds near the boundary for every first truncation leg. Identifying this scale with symplectic capacity and proving the full strict bound for every convex body are not in the shared Lean package. An [external Lean proof](#external-lean-proof-of-a-mission-statement) of the strict bound in the covering formulation is recorded separately. [Checked statements and receipt](FORMALIZATION.md).

- [Disproof of the proposed optimizer](PROOF.md)
- [Proof of the strict systolic bound](STRICT-BOUND.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #459](https://github.com/1337isnot1337/solved-conjectures/issues/459)
- [Independent rational pentagon fixture](PENTAGON.md)
- [Exact rational pentagon checker](check_pentagon.py)

## Prove2Me submissions

Lean gives the parallelogram scale and a strict improvement for parameters near one. The universal strict systolic bound and the symplectic interpretation remain outside this verification.

- [The actual cover has scale one and improves the proposed trapezoid](../../integrations/prove2me/missions/meylender-thalmaier-truncated-square/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_d6/hex_7c/Sol_Prove2MeMeylenderThalmaierTruncatedSquare_better_near_boundary.lean) · [@Nickrobbins95](https://prove2.me/submissions/dc569776-d903-400e-9ad0-abc4ff78720c) · 2026-12-09

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[Every convex body has ratio strictly below one in a genuine cut](../../integrations/prove2me/missions/meylender-thalmaier-truncated-square/strict-universal-bound.lean) · [Lean proof](../../integrations/mission-proofs/strict_universal_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For truncation legs $`0<a,b<1`$ and every compact convex planar body $`K`$ with nonempty interior, the square of the maximal four-shape covering scale of $`K`$ is strictly less than twice the product of the areas of $`K`$ and the truncated square. This is the strict bound in the covering formulation; identifying that scale with the Ekeland–Hofer–Zehnder capacity is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
