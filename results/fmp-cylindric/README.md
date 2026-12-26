# Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture

**Scope-dependent resolution.** Refutes the relaxed-seam, unpinned reading of Conjecture 7.9 and proves positivity for standard periodic partition boundaries.

- [Complete proof](PROOF.md)
- [Lean verification of both relaxed-seam unpinned counterexamples](FORMALIZATION.md) (standard-boundary positivity is not formalized)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #460](https://github.com/1337isnot1337/solved-conjectures/issues/460)
- [Exact counting and diagnostic checker](check.py)

## Prove2Me submissions

The acyclic 13-cell counterexample has linear coefficient −1/17160 under the relaxed seam convention. The standard periodic-boundary theorem is separate.

**Supporting statements**

- [The acyclic 13-cell example has linear coefficient −1/17160](../../integrations/prove2me/missions/fmp-cylindric/relaxed-seam-counterexample.lean) · [@vincentmele](https://prove2.me/submissions/b7f784bc-f13c-4f84-b5a9-9b835f63b86e) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/fmp-cylindric/relaxed-seam-counterexample.lean)

  For the acyclic 13-cell example with the relaxed seam, the polynomial counting fillings for all positive integer bounds has linear coefficient −1/17160. @vincentmele ported Cinna Davis’s Lean encoding and sample counts and added the decomposition by image size, the coefficient calculation and the comparison with the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FMPCylindric.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
