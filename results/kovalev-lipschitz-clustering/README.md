# Kovalev’s linear Lipschitz clustering questions

**Answered.** Constructs convex-hull-preserving finite-subset retractions with a dimension-free linear Lipschitz bound, uniformly for every target size.

- [Complete proof](PROOF.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #453](https://github.com/1337isnot1337/solved-conjectures/issues/453)
- [Short proof for consecutive sizes](CONSECUTIVE.md)

**Lean status:** full. [`KovalevLipschitzClustering.lean`](../../lean/Conjectures/KovalevLipschitzClustering.lean) proves the retraction theorem for every real or complex normed space, with only the standard axioms and no assumed theorem. The cited lower bound and the extension to spaces with a barycenter are not formalized. See the [formalization scope](FORMALIZATION.md).

## Prove2Me submissions

- [Simultaneous linear bound for all target sizes](../../integrations/prove2me/missions/kovalev-lipschitz-clustering/goal.lean) · [@vincentmele](https://prove2.me/submissions/a6968022-c58a-4282-b5d6-4199f8f120bb) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/kovalev-lipschitz-clustering.lean)

  For every real normed space and 1 ≤ k < n, the nonempty sets of at most n points retract onto those of at most k points within each input’s convex hull, with Hausdorff Lipschitz constant at most 2 + 32(n − 1). @FarzanAhmedHossain used Claude Opus 5.6 to formalize the answer to Leonid Kovalev’s Questions 6.5 and 6.6 in Cinna Davis’s project. @vincentmele ported the proof to the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/1952d62fe9c423d9bda5b75c83d460bd8113a442/lean/Conjectures/KovalevLipschitzClustering.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
