# Liang’s 0.3123 slice problem

**Status:** solved. This answers Open Problem 6.2 in Liang’s *Quaternary games with infinite misère quotients*. The smaller heap’s residue modulo seven, the gap’s residue modulo seven, and the equality flag determine the bulk outcome. The proof gives an exact table reduction for all pairs in the stated slice.

**Later acknowledgment.** In the [December revision](https://arxiv.org/pdf/2611.29198v3#page=2), Kai Liang credits Davis’s solution for the bulk of the slice with fixed heaps 1 and 2 in the note on [Open Problem 6.2](https://arxiv.org/pdf/2611.29198v3#page=13). This concerns the indicated slice of 0.3123.

**Lean status:** full. For 0.3123 the reduction modulo seven gives an exact outcome table and the bulk rule for [1, 2, x, y] from smaller heap 13. It also rules out a residues-only rule with a large-gap cutoff. [Lean source](../../lean/Conjectures/Liang03123.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#liang03123)

This does not claim to solve arbitrary heap sums of 0.3123 or to reprove its quotient infinitude, which Liang proved separately.

[Proof](PROOF.md) · [Audit](AUDIT.md) · [Exact certificate](verify.py) · [Independent checker](check_independent.cpp)

## Prove2Me submissions

- [Bulk losing positions in the four-heap slice](../../integrations/prove2me/missions/liang-03123-slice/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_1f/hex_9c/Sol_Prove2MeLiang03123_bulk_outcome.lean) · [@mrfancypants](https://prove2.me/submissions/947109e4-4940-45a5-afdf-277cb2253f7b) · 2026-12-15

**Supporting statements**

- [Exact normalization including the boundary and reachable prefixes](../../integrations/prove2me/missions/liang-03123-slice/exact-normalization.lean) · [@ichxorya](https://prove2.me/submissions/68e5edea-ac9f-4c37-ba5d-75d8177539cf) · 2026-12-17 · [Lean proof](../../integrations/mission-proofs/live/side/liang-03123-slice/exact-normalization.lean)

  In misère 0.3123, for all natural a ≤ b ≤ 2 and m,d ≥ 0, the outcome of (a,b,m,m+d) is unchanged when m and d are independently reduced modulo seven starting at thresholds 19 and 6 respectively, leaving smaller values unchanged. @ichxorya formalized the exact normalization for Cinna Davis’s solution to Liang’s Open Problem 6.2. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/liang-03123-slice/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
