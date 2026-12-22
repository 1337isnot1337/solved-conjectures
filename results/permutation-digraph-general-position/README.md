# Permutation digraph general position conjecture

**Disproved throughout its stated range.** For every $k\geq 3$ and $d\geq 2k$, a three-marker general position set is larger than the conjectured value. Optimizing the marker count gives an unbounded ratio to that value for fixed $k$ as $d$ grows. The proof also determines the order of magnitude uniformly in both parameters: a fraction of order $1/k$ of the vertices can be in general position.

**Lean status:** full. The three-marker bound strictly improves the proposed value for every k ≥ 3 and d ≥ 2k. The uniform upper and lower density bounds are also verified. [Lean source](../../lean/Conjectures/PermutationDigraphGP.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#permutationdigraphgp)

This refutes the sharpness conjecture after [Theorem 3.6 of Chandran et al.](https://arxiv.org/html/2604.15909#S3.SS3). It does not refute their lower bound or settle the separate exact-value question.

[Proof](PROOF.md) · [Source and verification audit](AUDIT.md) · [Directed BFS checker](verify.py)

## Prove2Me submissions

- [The marker lower bound strictly beats the conjectured value](../../integrations/prove2me/missions/permutation-digraph-general-position/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_07/hex_15/Sol_Prove2MePermutationDigraphGP_strict_improvement.lean) · [@ichxorya](https://prove2.me/submissions/21807974-a0c0-4a69-9319-4e0d149bf069) · 2026-12-16

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
