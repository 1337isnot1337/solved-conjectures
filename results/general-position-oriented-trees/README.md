# General position number of oriented trees

**Solved:** the general position number of each orientation of a finite tree is the minimum cost of a reachability-chain partition, where a chain of size one costs one and every longer chain costs two. A five-state recurrence evaluates the answer and recovers an optimal set in linear time directly from the orientation.

**Lean status:** full. For every orientation of a finite tree, the general position number equals the least sum of chain sizes truncated at two. The weighted edge-label identity is also verified. The runtime and reconstruction claims for the separate recurrence remain written. [Lean source](../../lean/Conjectures/OrientedTreeChains.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#orientedtreechains)

This is the oriented-tree question of [Chandran–Di Stefano–Erskine–Sreelatha–Thomas–Tuite, Problem 5.2](https://arxiv.org/html/2604.15909#S5). It does not settle the permutation or Kautz digraph questions in the same item, or the optimization over all orientations of a tree.

[Proof and recurrence](PROOF.md) · [Literature and test audit](AUDIT.md) · [Independent checker](verify.py)

## Prove2Me submissions

- [General position is a minimum cost reachability chain partition](../../integrations/prove2me/missions/general-position-oriented-trees/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_b9/hex_91/Sol_Prove2MeOrientedTreeGP_minimum_chain_partition.lean) · [@N3thunt3r69](https://prove2.me/submissions/43528d71-8abd-42a4-aaae-d1cc77d84996) · 2026-12-18

**Supporting statements**

- [Weighted selection with a path capacity equals the edge-label optimum](../../integrations/prove2me/missions/general-position-oriented-trees/weighted-edge-labels.lean) · [@ichxorya](https://prove2.me/submissions/b38c11b8-cc08-4879-8459-1daad1227170) · 2026-12-16 · [Lean proof](../../integrations/mission-proofs/live/side/general-position-oriented-trees/weighted-edge-labels.lean)

  For every orientation of a finite tree, every integer k at least one and arbitrary real vertex weights, the maximum weight of a set meeting each directed path at most k times equals the maximum weighted sum of label differences with 0 ≤ a ≤ b ≤ k, b−a ≤ 1 and b(u) ≤ a(v) on each arc u→v. @ichxorya formalized Cinna Davis’s written edge-label argument. The shared Lean package already ports this submission to Lean 4.35. [Lean source](https://github.com/prove2me/formalpedia/blob/9486ba4ce0ddd840ee9b40d13080bb2d2ff1913e/envs/0df444a/Solutions/hex_52/hex_6a/Sol_Prove2MeOrientedTreeGP_weighted_edge_labels.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
