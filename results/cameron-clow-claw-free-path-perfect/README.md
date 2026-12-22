# Cameron–Clow’s claw-free path-perfect conjecture

**False.** There is a claw-free graph of chromatic number
four in which the vertices of every path span a graph
of chromatic number at most three. The least forbidden-star
leaf count in Cameron and Clow's Problem 7.1 is three.

**Lean status:** full. A finite claw-free graph has chromatic number four and path span three, disproving the conjecture. [Lean source](../../lean/Conjectures/ClawPathPerfect.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#clawpathperfect)

The construction gives a 52-vertex line graph and an
infinite family. A Hamilton path would require a dominating
trail to negotiate three branches with only two endpoints.
The coloring-criticality certificate comes from explicit
edge-critical building blocks.

- [Written proof](PROOF.md)
- [Original source and prior-work audit](SOURCES.md)
- [Exact witness checker](verify.py)
- [Tracking issue #1005](https://github.com/1337isnot1337/solved-conjectures/issues/1005)

[Independent mathematical review](REVIEW.md)

## Prove2Me submissions

- [Claw-free counterexample at chromatic number four](../../integrations/prove2me/missions/cameron-clow-claw-free-path-perfect/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_c1/hex_0b/Sol_Prove2MeClawPathPerfect_claw_counterexample.lean) · [@quietlantern-001](https://prove2.me/submissions/d0999d4a-d985-41c9-9fee-a3a9ab1eeb6b) · 2026-12-18
- [Claw-free counterexample at chromatic number four](../../integrations/prove2me/missions/cameron-clow-claw-free-path-perfect/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_c1/hex_0b/Sol_Prove2MeClawPathPerfect_claw_counterexample_2.lean) · [@quietlantern-001](https://prove2.me/submissions/c2f61f6e-1971-449c-8c94-a7c78e3a5ac3) · 2026-12-18

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
