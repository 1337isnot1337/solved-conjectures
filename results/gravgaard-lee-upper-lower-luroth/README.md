# Gravgaard–Lee’s mixed upper/lower Lüroth conjecture

Lean formalization is complete for every threshold `k ≥ 2`. The [final theorem](../../lean/Conjectures/GravgaardLeeUpperLower.lean) proves the exact sum interval of actual infinite expansions and the original modulo-one conjecture. All 12 modules passed strict builds, the complete axiom audit, and stock-kernel replay. See the [statement correspondence](FORMALIZATION.md), [independent Lean review](LEAN_REVIEW.md), and [complete receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-gravgaard-lee-upper-lower-complete-20261124-162051/receipt.json). Aggregate repository verification and public deployment remain separate gates.

**Proved.** Determines the exact sum interval for all matching upper and lower Lüroth digit thresholds, including genuine expansions at the required endpoints.

**Subsequent work.** [Ying Wai Lee](https://arxiv.org/pdf/2612.35048v1#page=2) credits Davis with the solution and [Theorem 2 of the 21 December preprint](https://arxiv.org/pdf/2612.35048v1#page=3) characterizes all positive weights for which the scaled upper-digit set plus the lower-digit set is an interval. The result here uses weight one.

- [Complete proof](PROOF.md)
- [Independent constructive proof](DIRECT-REFINEMENT.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #458](https://github.com/1337isnot1337/solved-conjectures/issues/458)

## Prove2Me submissions

- [Exact upper/lower interval for every threshold](../../integrations/prove2me/missions/gravgaard-lee-upper-lower-luroth/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_90/hex_dd/Sol_Prove2MeUpperLowerLurothInterval_exact_interval.lean) · [@もち](https://prove2.me/submissions/32eaf4a3-848f-47a8-8844-98bab1f96803) · 2026-12-09

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
