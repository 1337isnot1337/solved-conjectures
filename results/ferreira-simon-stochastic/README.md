# Ferreira–Simon's stochastic-order conjecture

For the standard positive stable variable $`Z_\alpha`$ with Laplace transform $`e^{-t^\alpha}`$, the family

```math
\frac{Z_\alpha^{-\alpha}}{\Gamma(1-\alpha)},\qquad 0<\alpha<1,
```

decreases in the usual stochastic order. The proof constructs one coupling that is almost surely strictly decreasing for every pair of real parameters in the interval.

This proves Remark 7(b) of Ferreira and Simon, [*Mittag-Leffler functions and convex ordering*, arXiv:2512.04940v1](https://arxiv.org/pdf/2512.04940v1#page=18), printed page 18. The same stochastic assertion was proposed earlier in Simon's 2014 paper, Remark 9; those formulations count as one conjecture.

**Later treatment.** The paper acquired a third author and a new title. [Castillo, Ferreira and Simon, version 2, Remark 3(b)](https://arxiv.org/pdf/2512.04940v2#page=10), now prove the stochastic ordering. Their gamma-subordinator representation uses the same arrival times as the coupling here.

The construction uses the arrival times of a rate-one Poisson process. The normalized variable is the reciprocal of a sequence norm with exponent $`1/\alpha`$. The strict norm inequality gives the comparison for all parameters on one probability-one event. The proof also obtains the exponential and zero endpoint limits and the source's Mittag–Leffler bounds.

- [Complete proof](PROOF.md)
- [Source and priority audit](SOURCES.md)
- [Independent mathematical audit](AUDIT.md)
- [Issue 170](https://github.com/1337isnot1337/solved-conjectures/issues/170)

The proof is analytic and probabilistic. No numerical or finite-case inference is used, so there is no computational verifier to substitute for the written argument. The audit independently checks the stable scale, the order direction, the simultaneous event and both endpoints.

The complete proof passed independent internal review. No earlier full resolution was found in the documented search. The classical Poisson series and sequence-norm inequality are credited as prior mathematics. Inaccessible older papers and search limitations are recorded in the source audit.

**Lean status:** full. For arbitrary positive stable laws given by their Laplace transforms, all real tail probabilities of the normalized inverse variables are nonincreasing on the open unit interval. The stronger simultaneous coupling and endpoint limits remain written. [Lean source](../../lean/Conjectures/FerreiraSimonOrder.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#ferreirasimonorder)

## Prove2Me submissions

- [Stochastic order at every pair of interior parameters](../../integrations/prove2me/missions/ferreira-simon-stochastic/goal.lean) · [@vincentmele](https://prove2.me/submissions/d04c4952-9207-478d-9076-57a83be00294) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/ferreira-simon-stochastic.lean)

  For all 0 < a ≤ b < 1 and positive stable laws with Laplace transforms exp(−t^a) and exp(−t^b), the tail of Z_b^(−b)/Γ(1−b) is bounded above by that of Z_a^(−a)/Γ(1−a) at every real threshold. @vincentmele ported the Lean proof by OpenAI Codex and Cinna Davis, translating the support and Laplace conditions to the mission’s definition of a positive stable law. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/d4d2f269779610cfb43d7b2c25455af6687fc8cc/lean/Conjectures/FerreiraSimonOrder.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
