# Heim–Neuhauser–Tröger’s plane-partition polynomial Turán conjecture

**Proved.** The plane-partition polynomials satisfy the strict Turán inequality at every index $n\ge12$ and every real parameter $x\ge1$, as asserted in [Conjecture 2](https://doi.org/10.1007/s00026-022-00604-4). The specialization $x=1$ was already known.

A Fourier sign comparison proves the large-index range uniformly. Exact rational boxes cover the entire continuous saddle-parameter interval, and integer coefficient checks handle the remaining indices. No sampling assumption is used.

- [Lean theorems and verification receipt](FORMALIZATION.md)
- [Complete proof and reproduction instructions](PROOF.md)
- [Source and independent audit](AUDIT.md)
- [Exact Fourier certificate](heim-neuhauser-fourier-certificate.py)
- [Exact finite polynomial certificate](heim-neuhauser-plane-partition-check.py)
- [Discovery and review, issue #388](https://github.com/1337isnot1337/solved-conjectures/issues/388)

The written proof uses exact arithmetic. Lean verifies the inequality throughout the stated real-parameter and index ranges. External refereeing remains open.

**Related work.** [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P003995/v/1/paper.pdf#page=2) credits the tilting argument and finite checks here. His [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P003995/v/1/paper.pdf#page=1) gives consecutive root inequalities for subgroup polynomials of ranks three and four. Those polynomials have different weights from the plane-partition polynomials.

## Prove2Me submissions

- [The strict inequality at every real parameter x≥1 and n≥12](../../integrations/prove2me/missions/heim-neuhauser-troeger-plane-partition-turan/goal.lean) · [Lean port](../../integrations/mission-proofs/live/heim-neuhauser-troeger-plane-partition-turan.lean) · [@vincentmele](https://prove2.me/submissions/b268bf82-1d95-43c4-95b3-1503f4209547) · 2026-12-21. @vincentmele ported the repository’s Lean proof and added digit-comparison certificate lemmas and the PlanePartitionBridge translation. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/HeimNeuhauserPlanePartitionTheorems.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
