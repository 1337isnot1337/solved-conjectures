# Heim–Neuhauser’s plane-partition polynomization conjecture

**Proved.** The consecutive nth roots of the plane-partition polynomials strictly decrease for every $n\ge1$ when $x>5$, and for every $n\ge6$ when $x\ge1$. These are both clauses of [Conjecture 1 of *Polynomization of Sun’s conjecture*](https://doi.org/10.1007/s11139-026-01435-0).

**Pure power weights.** [Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P004819/v/1/paper.pdf#page=2) considers the same comparison of consecutive powers with weights $`j^\ell`$, for integral $`\ell\ge2`$. The largest real zero of the difference equals $`2^\ell`$ at index one and lies strictly between zero and $`2^\ell`$ at every higher index. The ordinary and plane-partition results use the divisor sums $`\sigma_1(j)`$ and $`\sigma_2(j)`$, respectively.

- [Lean theorems and verification receipt](FORMALIZATION.md)
- [Complete proof of the two parameter ranges](PROOF.md)
- [Primary source and review](AUDIT.md)
- [Exact finite endpoint certificate](../heim-neuhauser-troeger-plane-partition-turan/heim-neuhauser-plane-partition-check.py)
- [Discovery and review, issue #389](https://github.com/1337isnot1337/solved-conjectures/issues/389)

The proof uses the separate plane-partition Turán theorem for propagation. The [ordinary-partition polynomial conjecture](../heim-neuhauser-ordinary-darcais-root/) has its own entry. The full plane-partition proof awaits external refereeing.

## Prove2Me submissions

- [Both real-parameter clauses](../../integrations/prove2me/missions/heim-neuhauser-plane-partition-polynomization/goal.lean) · [Lean port](../../integrations/mission-proofs/live/heim-neuhauser-plane-partition-polynomization.lean) · [@vincentmele](https://prove2.me/submissions/53a83da7-5e54-4478-8fbb-a8e3bafbef7a) · 2026-12-21. @vincentmele ported the repository’s Lean proof, including the Heim–Neuhauser–Tröger Turán argument, and added digit-comparison certificate lemmas and the PlaneBridge translation. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/HeimNeuhauserPlanePartitionTheorems.lean)

**Supporting statements**

- [The exact threshold at the first index](../../integrations/prove2me/missions/heim-neuhauser-plane-partition-polynomization/sharp-first-comparison.lean) · [@garyholm](https://prove2.me/submissions/2ef7e924-043d-45e2-9d51-1f388b10524a) · 2026-12-08 · [Lean proof](../../integrations/mission-proofs/live/side/heim-neuhauser-plane-partition-polynomization/sharp-first-comparison.lean)

  For every real x > 0, the square root of the second plane-partition polynomial x(x+5)/2 is strictly less than the first polynomial x exactly when x > 5, establishing the sharp first comparison in Heim–Neuhauser Conjecture 1. @garyholm formalized the first comparison directly from the divisor-square coefficient recursion. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/heim-neuhauser-plane-partition-polynomization/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
