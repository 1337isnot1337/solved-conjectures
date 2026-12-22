# Plambeck–Siegel infinite quotient conjecture for 0.3312

**Status:** proved. The full misère quotient of 0.3312 is infinite, answering Kai Liang’s Open Problem 6.1 and the conjectured infinitude of the last of Plambeck and Siegel’s four outstanding quaternary quotients.

**Lean status:** full. In 0.3312 the heaps of sizes 22 + 6i are pairwise inequivalent. Explicit two-heap contexts distinguish each pair, giving an infinite misère quotient. The four-heap supplement remains written. [Lean source](../../lean/Conjectures/PlambeckSiegel03312.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#plambecksiegel03312)

An exact finite transfer certificate determines the outcome of every position of at most three heaps of arbitrary sizes. It produces infinitely many pairwise inequivalent single heaps, distinguished by pairs of equal heaps. The full quotient has not been classified.

[Proof](PROOF.md) · [Audit](AUDIT.md) · [Exact certificate](verify.py) · [Independent checker](check_independent.cpp) · [Four-heap supplement](FOUR-HEAPS.md)
