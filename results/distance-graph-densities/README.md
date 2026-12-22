# Distance graphs with three missing differences

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

Carraher et al., arXiv Conjecture 38 proved for all admissible parameters. Conjecture 39 fails for every `k=50,59,68,…`. The [corrected formula](CLASSIFICATION.md) gives all densities for gaps five and seven.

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

- [Exact independence and circle values over the full family](../../integrations/prove2me/missions/distance-graph-gap-5/goal.lean) · [Lean port](../../integrations/mission-proofs/live/distance-graph-gap-5.lean) · [@vincentmele](https://prove2.me/theorems/64f89ef6-f1fd-5532-ac41-75aff75628c0?view=graph) · 2026-12-20. Port of [Solved Conjectures at 63769c62](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b).
- [Exact independence and circle values over the full family](../../integrations/prove2me/missions/distance-graph-gap-7/goal.lean) · [Lean port](../../integrations/mission-proofs/live/distance-graph-gap-7.lean) · [@vincentmele](https://prove2.me/theorems/1ad11dec-3840-52c8-b0c0-3a5b5d38eadb?view=graph) · 2026-12-20. Port of [Solved Conjectures at 63769c62](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b).

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
