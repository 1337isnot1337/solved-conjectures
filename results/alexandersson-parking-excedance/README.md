# Alexandersson’s parking-function excedance conjecture

**Refuted.** The excedance enumerator of parking functions of length 17 is not real-rooted. This disproves the unrestricted claim in [Alexandersson’s 2026 open-problem list](https://www.symmetricfunctions.com/realRootedOpenProblems.htm) that these polynomials are real-rooted and consecutively interlacing.

A counting recurrence produces the coefficients exactly. At `t = −1/5`, the polynomial violates the Laguerre inequality required of any real-rooted polynomial. A separate counting recurrence agrees on the coefficients. Neither method estimates roots numerically.

- [Lean formalization](FORMALIZATION.md)
- [Proof and rational certificate](PROOF.md)
- [Attribution, source search, and independent audit](AUDIT.md)
- [Exact checker](verify.py)
- [Discovery and review, issue #106](https://github.com/1337isnot1337/solved-conjectures/issues/106)

Run `python3 results/alexandersson-parking-excedance/verify.py` from the repository root. Internally reviewed computer-assisted disproof.

**Lean status:** full. Lean proves the marked counting recurrence and its bijection with actual parking words, identifies the exact length-17 coefficient row, and proves the existence of a nonreal root.

## Prove2Me submissions

- [The actual parking-word enumerator has a nonreal root](../../integrations/prove2me/missions/alexandersson-parking-excedance/goal.lean) · [Lean port](../../integrations/mission-proofs/live/alexandersson-parking-excedance.lean) · [@vincentmele](https://prove2.me/theorems/5b87cb1a-ef3a-511c-bf92-e14287310872?view=graph) · 2026-12-20. Port of [Solved Conjectures at 63769c62](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b).

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
