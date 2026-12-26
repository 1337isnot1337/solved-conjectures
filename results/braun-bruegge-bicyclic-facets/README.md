# Braun–Bruegge’s bicyclic facet conjectures

**Proved.** Proves the sharp global bicyclic facet maximum and the exact theta-graph optimizers, including the previously open mixed-parity cases.

- [Complete proof](PROOF.md)
- [Exact theta optimizer proof](THETA-MAXIMIZER.md)
- [Complete Lean verification of both theorems](FORMALIZATION.md)
- [Exact mixed-parity bound checker](check.py)
- [Exact optimizer checker](check_maximizer.py)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #481](https://github.com/1337isnot1337/solved-conjectures/issues/481)

## Prove2Me submissions

- [Uniform maximum and attainment](../../integrations/prove2me/missions/braun-bruegge-bicyclic-facets/goal.lean) · [Lean port](../../integrations/mission-proofs/live/braun-bruegge-bicyclic-facets.lean) · [@vincentmele](https://prove2.me/submissions/751eb3bc-9f57-4d94-8cb0-040406c9ed0b) · 2026-12-21. @vincentmele ported the repository’s Lean proof, which uses Braun and Bruegge’s graph reductions, and supplied a cheaper certified upper-bound computation for the mixed-parity rows and BraunMaxBridge. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/BraunBrueggeBicyclicMaximum.lean)
- [Exact facet maximum and every optimal path triple](../../integrations/prove2me/missions/braun-bruegge-theta-optimizer/goal.lean) · [Lean port](../../integrations/mission-proofs/live/braun-bruegge-theta-optimizer.lean) · [@vincentmele](https://prove2.me/submissions/38a9b6de-a8b7-4779-a782-32181fd9765d) · 2026-12-21. @vincentmele ported the repository’s Lean proof, added faster certified bounds for the theta and mixed-parity rows, and supplied ThetaBridge. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/BraunBrueggeThetaOptimizer.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
