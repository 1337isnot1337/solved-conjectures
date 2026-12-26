# Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement asymptotic conjecture

**Disproved.** Refutes every proposed fixed power exponent by exact finite two-branch counting and saturation of the occupation loss.

- [Complete proof](PROOF.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #442](https://github.com/1337isnot1337/solved-conjectures/issues/442)

## Lean proof of the power estimate

[Jaaaayden](https://github.com/Jaaaayden), using Claude Opus 5.6, [proved](https://github.com/1337isnot1337/solved-conjectures/pull/2916) that multiplying the proportion of separable derangements by any positive power of the length gives a sequence tending to infinity. This is the power estimate used to disprove the proposed count asymptotic. Whether the proportion itself tends to zero is a [separate question](../separable-derangements-limit/).

[Mission statement](../../integrations/mission-proofs/../prove2me/missions/separable-derangement-limit/slower-than-every-power.lean) · [Lean proof](../../integrations/mission-proofs/slower_than_every_power.lean) · [Checks](../../integrations/mission-proofs/README.md#reproduce-the-checks)
