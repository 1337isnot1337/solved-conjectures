# Distance graphs with three missing differences

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

Carraher et al., arXiv Conjecture 38 proved for all admissible parameters. Conjecture 39 fails for every `k=50,59,68,…`. The [corrected formula](CLASSIFICATION.md) gives all densities for gaps five and seven.

**Related work.** The [three-difference theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/haralambis-three-differences/README.md) expresses the density for any three distinct positive integers as a maximum over circle rotations. [Pullagurla](https://zenodo.org/records/25078174/files/motzkin-three-differences-compact-abelian.pdf#page=3) credits that proof and extends the characterization to abelian groups under an infinite-subgroup hypothesis. The formulas here evaluate the densities for two specific families and identify the incorrect branch of Conjecture 39.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
c++ -std=c++20 -O3 results/distance-graph-densities/verify.cpp -o /tmp/verify-distance-graphs
/tmp/verify-distance-graphs
python3 results/distance-graph-densities/counterexample.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

Complete Lean formalization. The `ThreeDistanceGraph` modules prove the density and circle formulas for every positive `k`, all exceptional small cases, explicit optimal periodic constructions, and the infinite family of strict counterexamples to Conjecture 39. See [the checked proof](LEAN.md) and [the status report](../../docs/lean-status.md).

## Supporting files

- [`CLASSIFICATION.md`](CLASSIFICATION.md)
- [`counterexample.py`](counterexample.py)
- [`verify.cpp`](verify.cpp)

## Prove2Me submissions

- [Exact independence and circle values over the full family](../../integrations/prove2me/missions/distance-graph-gap-5/goal.lean) · [Lean port](../../integrations/mission-proofs/live/distance-graph-gap-5.lean) · [@vincentmele](https://prove2.me/submissions/a6fed3ca-0cd1-43fb-b4e7-96c6e3d981d4) · 2026-12-20. Port of [the Lean proof at 63769c62](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/ThreeDistanceGraphTheorem.lean).
- [Exact independence and circle values over the full family](../../integrations/prove2me/missions/distance-graph-gap-7/goal.lean) · [Lean port](../../integrations/mission-proofs/live/distance-graph-gap-7.lean) · [@vincentmele](https://prove2.me/submissions/095f4318-ddd7-42e3-bfb3-b6c5275ed25b) · 2026-12-20. Port of [the Lean proof at 63769c62](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/ThreeDistanceGraphTheorem.lean).

**Supporting statements**

- [The strictly discrepant residue subclass](../../integrations/prove2me/missions/distance-graph-gap-7/infinite-disagreement.lean) · [@vincentmele](https://prove2.me/submissions/143bd4bb-8752-4420-a0d0-ace47537468b) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/distance-graph-gap-7/infinite-disagreement.lean)

  For k ≥ 50 congruent to 5 modulo 9, the prediction in Carraher et al.’s Conjecture 39 exceeds the maximal upper density of integer sets avoiding differences 1, k and k + 7 by exactly (k − 41)/(9(k + 1)(k + 8)). OpenAI Codex and Cinna Davis proved and formalized the density formulas. @vincentmele ported the Lean proof and showed that the two definitions of packing density agree. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/a7b1ca1a96abc67e1dbc6c547629409c25ad2964/lean/Conjectures/ThreeDistanceGraphCounterexamples.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
