# Permutation digraph general position conjecture

**Disproved throughout its stated range.** For every $k\geq 3$ and $d\geq 2k$, a three-marker general position set is larger than the conjectured value. Optimizing the marker count gives an unbounded ratio to that value for fixed $k$ as $d$ grows. The proof also determines the order of magnitude uniformly in both parameters: a fraction of order $1/k$ of the vertices can be in general position.

**Lean status:** full. The three-marker bound strictly improves the proposed value for every k ≥ 3 and d ≥ 2k. The uniform upper and lower density bounds are also verified. [Lean source](../../lean/Conjectures/PermutationDigraphGP.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#permutationdigraphgp)

This refutes the sharpness conjecture after [Theorem 3.6 of Chandran et al.](https://arxiv.org/html/2604.15909#S3.SS3). It does not refute their lower bound or settle the separate exact-value question.

[Proof](PROOF.md) · [Source and verification audit](AUDIT.md) · [Directed BFS checker](verify.py)

**Later work.** [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P011236/v/1/paper.pdf#page=1) cites this marker construction. [Theorem 4](https://worldresearchstate.com/research/papers/WRS-P011236/v/1/paper.pdf#page=6) gives a finite counting formula and shows that the optimal density has a limit as the alphabet grows at fixed word length. [Theorem 5](https://worldresearchstate.com/research/papers/WRS-P011236/v/1/paper.pdf#page=7) reduces the maximum to finitely many independence problems. These computations can take exponential time. The paper also treats the separate Kautz digraph question.

## Prove2Me submissions

- [The marker lower bound strictly beats the conjectured value](../../integrations/prove2me/missions/permutation-digraph-general-position/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_07/hex_15/Sol_Prove2MePermutationDigraphGP_strict_improvement.lean) · [@ichxorya](https://prove2.me/submissions/21807974-a0c0-4a69-9319-4e0d149bf069) · 2026-12-16

**Supporting statements**

- [Uniform lower and upper general-position density bounds](../../integrations/prove2me/missions/permutation-digraph-general-position/density-bounds.lean) · [@ichxorya](https://prove2.me/submissions/a41c4acf-ef8d-48c4-a7eb-d7749dfc6e4d) · 2026-12-16 · [Lean proof](../../integrations/mission-proofs/live/side/permutation-digraph-general-position/density-bounds.lean)

  For every k ≥ 3 and d ≥ 2k, the maximum general-position fraction of injective length-k words on k+d symbols, with arcs shifting left and appending an unused symbol, lies between 2/(3ek) and 2/(2k+1), inclusive. OpenAI Codex and Cinna Davis supplied the written bounds for the permutation digraph problem of Chandran and collaborators. @ichxorya formalized both density bounds in Lean. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/permutation-digraph-general-position/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
