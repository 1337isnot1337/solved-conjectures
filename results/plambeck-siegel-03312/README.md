# Plambeck–Siegel infinite quotient conjecture for 0.3312

**Status:** proved. The full misère quotient of 0.3312 is infinite, answering Kai Liang’s Open Problem 6.1 and the conjectured infinitude of the last of Plambeck and Siegel’s four outstanding quaternary quotients.

**Later acknowledgment.** In the [December revision](https://arxiv.org/pdf/2611.29198v3#page=2), Kai Liang credits Davis’s proof that the full quotient of 0.3312 is infinite in the note on [Open Problem 6.1](https://arxiv.org/pdf/2611.29198v3#page=13). Infinitude leaves the structure of the quotient to be determined.

**Lean status:** full. In 0.3312 the heaps of sizes 22 + 6i are pairwise inequivalent. Explicit two-heap contexts distinguish each pair, giving an infinite misère quotient. The four-heap supplement remains written. [Lean source](../../lean/Conjectures/PlambeckSiegel03312.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#plambecksiegel03312)

An exact finite transfer certificate determines the outcome of every position of at most three heaps of arbitrary sizes. It produces infinitely many pairwise inequivalent single heaps, distinguished by pairs of equal heaps. The full quotient has not been classified.

[Proof](PROOF.md) · [Audit](AUDIT.md) · [Exact certificate](verify.py) · [Independent checker](check_independent.cpp) · [Four-heap supplement](FOUR-HEAPS.md)

## Prove2Me submissions

- [Infinitely many inequivalent singletons with concrete contexts](../../integrations/prove2me/missions/plambeck-siegel-03312/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_e2/hex_50/Sol_Prove2MePlambeckSiegel03312_infinite_quotient.lean) · [@mrfancypants](https://prove2.me/submissions/1552ede1-6110-430c-94e7-3f9c40e04b8d) · 2026-12-15

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
