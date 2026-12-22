# General position number of oriented trees

**Solved:** the general position number of each orientation of a finite tree is the minimum cost of a reachability-chain partition, where a chain of size one costs one and every longer chain costs two. A five-state recurrence evaluates the answer and recovers an optimal set in linear time directly from the orientation.

This is the oriented-tree question of [Chandran–Di Stefano–Erskine–Sreelatha–Thomas–Tuite, Problem 5.2](https://arxiv.org/html/2604.15909#S5). It does not settle the permutation or Kautz digraph questions in the same item, or the optimization over all orientations of a tree.

[Proof and recurrence](PROOF.md) · [Literature and test audit](AUDIT.md) · [Independent checker](verify.py)

## Prove2Me submissions

- [General position is a minimum cost reachability chain partition](../../integrations/prove2me/missions/general-position-oriented-trees/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_b9/hex_91/Sol_Prove2MeOrientedTreeGP_minimum_chain_partition.lean) · [@N3thunt3r69](https://prove2.me/submissions/43528d71-8abd-42a4-aaae-d1cc77d84996) · 2026-12-18

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
