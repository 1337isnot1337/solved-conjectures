# Ćurgus–Mascioni’s Fréchet root-matching extremizer question

**Answered.** Proves general attainment and the exact lower-degree loss at infinity, refutes general uniqueness, and determines the source cubic value and unique extremizer.

- [Complete proof](PROOF.md)
- [Lean proof of all four parts](FORMALIZATION.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #438](https://github.com/1337isnot1337/solved-conjectures/issues/438)

## Prove2Me submissions

- [Attainment in every nontrivial degree-at-most space](../../integrations/prove2me/missions/curgus-mascioni-frechet/goal.lean) · [@vincentmele](https://prove2.me/submissions/fd7b7af2-e108-49fc-b165-84eba5438c17) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/curgus-mascioni-frechet.lean)

  For every n ≥ 1 and complex constant-coefficient differential operator with nonzero constant term, some polynomial of degree 1 through n attains the largest Fréchet distance between its roots and those of its image. Cinna Davis contributed the written resolution and the earlier quadratic Lean argument. @FarzanAhmedHossain proved attainment in Lean with Claude Opus 5.6, and @vincentmele ported the proofs. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f0e1fdd06233e1522bc1eabe91db7e3231e44d9e/lean/Conjectures/CurgusMascioniExtremizer.lean) · [Quadratic case](https://github.com/1337isnot1337/solved-conjectures/blob/6e0c681cee42f7d444cd25e7ed32d37c3be8299d/lean/Conjectures/CurgusMascioniQuadratic.lean)

**Supporting statements**

- [A continuum of maximizing root diameters](../../integrations/prove2me/missions/curgus-mascioni-frechet/quadratic-nonuniqueness.lean) · [@vincentmele](https://prove2.me/submissions/54d049d9-aa6a-4bf4-bb99-1c095d7609c1) · 2026-12-21 · [Lean proof](../../integrations/mission-proofs/live/side/curgus-mascioni-frechet/quadratic-nonuniqueness.lean)

  For the operator I + D²/2 the maximal root-matching distance in degrees one and two is 1, attained by every X² − w with real w between 0 and 1 inclusive and root diameter 2√w. Cinna Davis gave the written resolution and the quadratic Lean proof, using the estimate in Ćurgus and Mascioni’s Example 12.2. @vincentmele related the operator, root matchings and diameters to the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/6e0c681cee42f7d444cd25e7ed32d37c3be8299d/lean/Conjectures/CurgusMascioniQuadratic.lean)

- [Exact lower-degree bound at large root diameter](../../integrations/prove2me/missions/curgus-mascioni-frechet/loss-at-infinity.lean) · [@vincentmele](https://prove2.me/submissions/86dd1781-7de0-4386-8db0-86659cbb508b) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/side/curgus-mascioni-frechet/loss-at-infinity.lean)

  For n ≥ 2 and a complex constant-coefficient differential operator of order at most n with nonzero constant term, the supremum of the root-matching distance over degree-n polynomials of root diameter at least R tends to the optimum in degrees 1 through n − 1 as R tends to infinity. @vincentmele ported Cinna Davis’s quadratic Lean results and @FarzanAhmedHossain’s formalization with Claude Opus 5.6 of Cinna Davis’s argument at infinity. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f0e1fdd06233e1522bc1eabe91db7e3231e44d9e/lean/Conjectures/CurgusMascioniExtremizer.lean) · [Quadratic case](https://github.com/1337isnot1337/solved-conjectures/blob/6e0c681cee42f7d444cd25e7ed32d37c3be8299d/lean/Conjectures/CurgusMascioniQuadratic.lean)

- [The original cubic operator’s exact value and equality cases](../../integrations/prove2me/missions/curgus-mascioni-frechet/cubic-example.lean) · [@vincentmele](https://prove2.me/submissions/51908acd-c8e9-4c36-963e-28a4d20974b1) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/side/curgus-mascioni-frechet/cubic-example.lean)

  For I + (2/3)D + (2/9)D² − (4/27)D³ the maximum root-matching distance in degrees one through three is 2, attained exactly by nonzero scalar multiples of translates of (X − 1)²(X + 1). Ćurgus and Mascioni supplied the cubic example. Cinna Davis classified the extremizers. @vincentmele ported Cinna Davis’s quadratic Lean results and @FarzanAhmedHossain’s proof of the classification with Claude Opus 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f0e1fdd06233e1522bc1eabe91db7e3231e44d9e/lean/Conjectures/CurgusMascioniExtremizer.lean) · [Quadratic case](https://github.com/1337isnot1337/solved-conjectures/blob/6e0c681cee42f7d444cd25e7ed32d37c3be8299d/lean/Conjectures/CurgusMascioniQuadratic.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
